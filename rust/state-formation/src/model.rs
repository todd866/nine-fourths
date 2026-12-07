use serde::Serialize;

/// Fixed parameter values used in the sweep and warning experiments.
#[derive(Clone, Copy, Debug, Serialize)]
pub struct Parameters {
    /// Intrinsic regeneration rate of complexity.
    pub r: f64,
    /// Carrying capacity of complexity.
    pub k: f64,
    /// Attack rate in the saturating response.
    pub a: f64,
    /// Handling time in the saturating response.
    pub h: f64,
    /// Conversion efficiency for growth of the extracting population.
    pub e: f64,
    /// Mortality rate of individuals in extracting roles.
    pub m: f64,
    /// Fraction of total draw flowing into the monument stock.
    pub fraction: f64,
    /// Monument decay rate.
    pub decay: f64,
}

/// Complexity, extracting population, and monument stock.
#[derive(Clone, Copy, Debug, PartialEq, Serialize)]
pub struct State {
    /// Complexity reservoir, representing the activity of individuals.
    pub c: f64,
    /// Individuals in extracting roles.
    pub e: f64,
    /// Monument stock.
    pub m: f64,
}

impl State {
    pub(crate) fn add_scaled(self, other: Self, scale: f64) -> Self {
        Self {
            c: self.c + scale * other.c,
            e: self.e + scale * other.e,
            m: self.m + scale * other.m,
        }
    }

    pub(crate) fn physical(self) -> bool {
        [self.c, self.e, self.m]
            .into_iter()
            .all(|value| value.is_finite() && value >= 0.0)
    }
}

/// A Jacobian eigenvalue represented by its real and imaginary parts.
#[derive(Clone, Copy, Debug, Serialize)]
pub struct Eigenvalue {
    /// Real part.
    pub re: f64,
    /// Imaginary part.
    pub im: f64,
}

/// Linear stability from the largest real part of the Jacobian eigenvalues.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Stability {
    /// All real parts are negative.
    Stable,
    /// The leading real part is zero within floating-point tolerance.
    Critical,
    /// At least one real part is positive.
    Unstable,
}

/// The physical reservoir-only or coexistence equilibrium.
#[derive(Clone, Copy, Debug, Serialize)]
pub struct Equilibrium {
    /// Equilibrium stocks.
    pub state: State,
    /// Eigenvalues for the full three-dimensional Jacobian.
    pub eigenvalues: [Eigenvalue; 3],
    /// Linear stability of this equilibrium.
    pub stability: Stability,
    /// Whether the equilibrium supports individuals in extracting roles.
    pub coexistence: bool,
}

/// The consumer-resource model at a fixed tightness.
#[derive(Clone, Copy, Debug)]
pub struct Model {
    tightness: f64,
}

impl Model {
    /// Fixed parameters of the model.
    pub const PARAMETERS: Parameters = Parameters {
        r: 1.0,
        k: 4.0,
        a: 1.0,
        h: 1.0,
        e: 0.5,
        m: 0.5,
        fraction: 0.25,
        decay: 0.25,
    };

    /// Initial stocks shared by all trajectories in the deterministic sweep.
    pub const INITIAL: State = State {
        c: Self::PARAMETERS.k,
        e: 0.5,
        m: 0.0,
    };

    /// Construct a model for a finite nonnegative tightness.
    pub fn new(tightness: f64) -> Result<Self, &'static str> {
        if !tightness.is_finite() || tightness < 0.0 {
            return Err("tightness must be finite and nonnegative");
        }
        Ok(Self { tightness })
    }

    fn per_capita(self, c: f64) -> f64 {
        let p = Self::PARAMETERS;
        self.tightness * (p.a * c / (1.0 + p.a * p.h * c))
    }

    /// Total draw by the individuals in extracting roles.
    pub fn draw(self, state: State) -> f64 {
        self.per_capita(state.c) * state.e
    }

    /// Time derivatives at the given stocks.
    pub fn derivative(self, state: State) -> State {
        let p = Self::PARAMETERS;
        let draw = self.draw(state);
        State {
            c: p.r * state.c * (1.0 - state.c / p.k) - draw,
            e: p.e * draw - p.m * state.e,
            m: p.fraction * draw - p.decay * state.m,
        }
    }

    /// Advance one classical RK4 step, rejecting invalid steps and stocks.
    pub fn step(self, state: State, dt: f64) -> Result<State, &'static str> {
        if !dt.is_finite() || dt <= 0.0 {
            return Err("step size must be finite and positive");
        }
        if !state.physical() {
            return Err("initial stocks must be finite and nonnegative");
        }
        let k1 = self.derivative(state);
        let second = state.add_scaled(k1, dt / 2.0);
        let k2 = self.derivative(second);
        let third = state.add_scaled(k2, dt / 2.0);
        let k3 = self.derivative(third);
        let fourth = state.add_scaled(k3, dt);
        let k4 = self.derivative(fourth);
        let slope = k1
            .add_scaled(k2, 2.0)
            .add_scaled(k3, 2.0)
            .add_scaled(k4, 1.0);
        let next = state.add_scaled(slope, dt / 6.0);
        if [second, third, fourth, next]
            .into_iter()
            .all(State::physical)
        {
            Ok(next)
        } else {
            Err("RK4 left the physical domain; reduce the step size")
        }
    }

    /// Tightness at which the extracting population can invade at capacity.
    pub fn invasion_threshold() -> f64 {
        let p = Self::PARAMETERS;
        p.m * (p.h + 1.0 / (p.a * p.k)) / p.e
    }

    /// Closed-form Hopf tightness from the positive turning point of the resource nullcline.
    pub fn closed_form_hopf() -> f64 {
        let p = Self::PARAMETERS;
        let c_hopf = (p.k - 1.0 / (p.a * p.h)) / 2.0;
        p.m * (p.h + 1.0 / (p.a * c_hopf)) / p.e
    }

    /// Locate the zero of the coexistence Jacobian trace by bisection.
    pub fn numerical_hopf() -> f64 {
        let mut below = 1.3;
        let mut above = 2.0;
        for _ in 0..48 {
            let tightness = f64::midpoint(below, above);
            let model = Self { tightness };
            if model.planar_jacobian(model.coexistence())[0][0] < 0.0 {
                below = tightness;
            } else {
                above = tightness;
            }
        }
        f64::midpoint(below, above)
    }

    fn coexistence(self) -> State {
        let p = Self::PARAMETERS;
        let c = p.m / (p.a * (p.e * self.tightness - p.m * p.h));
        let draw = p.r * c * (1.0 - c / p.k);
        State {
            c,
            e: p.e * draw / p.m,
            m: p.fraction * draw / p.decay,
        }
    }

    /// Full Jacobian of the three stock derivatives.
    pub fn jacobian(self, state: State) -> [[f64; 3]; 3] {
        let p = Self::PARAMETERS;
        let [draw_c, draw_e] = self.draw_gradient(state);
        [
            [p.r * (1.0 - 2.0 * state.c / p.k) - draw_c, -draw_e, 0.0],
            [p.e * draw_c, p.e * draw_e - p.m, 0.0],
            [p.fraction * draw_c, p.fraction * draw_e, -p.decay],
        ]
    }

    fn draw_gradient(self, state: State) -> [f64; 2] {
        let p = Self::PARAMETERS;
        [
            p.a * self.tightness * state.e / (1.0 + p.a * p.h * state.c).powi(2),
            self.per_capita(state.c),
        ]
    }

    pub(crate) fn planar_jacobian(self, state: State) -> [[f64; 2]; 2] {
        let [[a, b, _], [c, d, _], _] = self.jacobian(state);
        [[a, b], [c, d]]
    }

    /// Equilibrium with positive complexity and its linear stability.
    ///
    /// At and below the invasion threshold, this returns the reservoir-only branch.
    pub fn equilibrium(self) -> Equilibrium {
        let p = Self::PARAMETERS;
        let coexistence = self.tightness > Self::invasion_threshold();
        let state = if coexistence {
            self.coexistence()
        } else {
            State {
                c: p.k,
                e: 0.0,
                m: 0.0,
            }
        };
        let [[a, b], [c, d]] = self.planar_jacobian(state);
        let center = (a + d) / 2.0;
        let discriminant = ((a - d) / 2.0).powi(2) + b * c;
        let offset = discriminant.abs().sqrt();
        let pair = if discriminant < 0.0 {
            [
                Eigenvalue {
                    re: center,
                    im: offset,
                },
                Eigenvalue {
                    re: center,
                    im: -offset,
                },
            ]
        } else {
            [
                Eigenvalue {
                    re: center + offset,
                    im: 0.0,
                },
                Eigenvalue {
                    re: center - offset,
                    im: 0.0,
                },
            ]
        };
        let leading = pair[0].re.max(-p.decay);
        let stability = if leading.abs() <= 8.0 * f64::EPSILON {
            Stability::Critical
        } else if leading > 0.0 {
            Stability::Unstable
        } else {
            Stability::Stable
        };
        Equilibrium {
            state,
            eigenvalues: [
                pair[0],
                pair[1],
                Eigenvalue {
                    re: -p.decay,
                    im: 0.0,
                },
            ],
            stability,
            coexistence,
        }
    }
}
