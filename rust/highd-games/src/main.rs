//! JSON Lines interface for experiments and independent map checks.

use std::{
    error::Error,
    io::{self, BufRead, Write},
    process::ExitCode,
};

use highd_games::{
    Game, Ladder, Learning, MetatimeRun, Observation, PropagateRequest, RpsRun, Run, observe,
    observe_ladder, observe_metatime, propagate_unitary, rps,
};
use serde::{Deserialize, Serialize};

const HELP: &str = "+highd-games run  Read one or more JSON Lines experiment requests from stdin.
  Required per line: n, gamma, alpha, beta, seed (unsigned integer).
  Optional: payoff_sd (1), initial_seed (seed), burn (12000),
            samples (8192), max_period (2048), history (2), ladder (false).
highd-games map  Read one or more JSON Lines deterministic map requests.
  Required per line: n, alpha, beta, alice, bob, logits.
  Optional: tangent.
  Matrices are flattened in each player's own row orientation.
highd-games rps  Read zero-sum continuous-time replicator experiment requests.
  Required per line: tie, initial (two rock/paper/scissors policies), dt,
            steps_per_sample, samples.
highd-games metatime  Read two-player reversible metatime self-knowledge requests.
  Required per line: n, d, gamma, alpha, beta, internal_gain, integrator_dt,
            schedule, seed, burn, samples.
  Optional: payoff_sd (1), readout_lr (0), nonlinearity (0).
highd-games propagate  Read standalone reversible unitary propagator requests.
  Required per line: d, seed, stream, dt, total_time.
  Optional: nonlinearity (0), mix_vector.
Each command writes one JSON result per input line.";

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Experiment {
    n: usize,
    gamma: f64,
    alpha: f64,
    beta: f64,
    seed: u64,
    payoff_sd: Option<f64>,
    initial_seed: Option<u64>,
    #[serde(default = "default_burn")]
    burn: usize,
    #[serde(default = "default_samples")]
    samples: usize,
    max_period: Option<usize>,
    #[serde(default = "default_history")]
    history: usize,
    #[serde(default)]
    ladder: bool,
}

fn default_burn() -> usize {
    12000
}

fn default_samples() -> usize {
    8192
}

fn default_history() -> usize {
    2
}

#[derive(Serialize)]
struct Record {
    n: usize,
    gamma: f64,
    alpha: f64,
    beta: f64,
    seed: u64,
    payoff_sd: f64,
    run: Run,
    observation: Observation,
    #[serde(skip_serializing_if = "Option::is_none")]
    ladder: Option<[Ladder; 2]>,
}

impl Experiment {
    fn execute(self) -> Result<Record, Box<dyn Error>> {
        let payoff_sd = match self.payoff_sd {
            Some(sd) if sd.is_finite() && sd > 0.0 => sd,
            Some(_) => return Err("payoff_sd must be finite and positive".into()),
            None => 1.0,
        };
        let run = Run {
            initial_seed: match self.initial_seed {
                Some(seed) => seed,
                None => self.seed,
            },
            measurement_seed: self.seed,
            burn: self.burn,
            samples: self.samples,
            max_period: match self.max_period {
                Some(steps) => steps,
                None => 2048.min(self.samples / 3),
            },
            history: self.history,
        };
        let learning = Learning::new(self.alpha, self.beta * payoff_sd)?;
        let game = Game::gaussian(self.n, self.gamma, self.seed)?;
        let (observation, ladder) = if self.ladder {
            let (observation, ladder) = observe_ladder(&game, learning, run)?;
            (observation, Some(ladder))
        } else {
            (observe(&game, learning, run)?, None)
        };
        Ok(Record {
            n: self.n,
            gamma: self.gamma,
            alpha: self.alpha,
            beta: self.beta,
            seed: self.seed,
            payoff_sd,
            run,
            observation,
            ladder,
        })
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct MapRequest {
    n: usize,
    alpha: f64,
    beta: f64,
    alice: Vec<f64>,
    bob: Vec<f64>,
    logits: Vec<f64>,
    tangent: Option<Vec<f64>>,
}

fn process(command: &str, line: &str, output: &mut impl Write) -> Result<(), Box<dyn Error>> {
    if command == "run" {
        let input: Experiment = serde_json::from_str(line)?;
        serde_json::to_writer(&mut *output, &input.execute()?)?;
    } else if command == "rps" {
        let input: RpsRun = serde_json::from_str(line)?;
        serde_json::to_writer(&mut *output, &rps(input)?)?;
    } else if command == "metatime" {
        let input: MetatimeRun = serde_json::from_str(line)?;
        serde_json::to_writer(&mut *output, &observe_metatime(input)?)?;
    } else if command == "propagate" {
        let input: PropagateRequest = serde_json::from_str(line)?;
        serde_json::to_writer(&mut *output, &propagate_unitary(input)?)?;
    } else {
        let input: MapRequest = serde_json::from_str(line)?;
        let game = Game::new(input.n, input.alice, input.bob)?;
        let learning = Learning::new(input.alpha, input.beta)?;
        let step = game.step(learning, &input.logits, input.tangent.as_deref())?;
        serde_json::to_writer(&mut *output, &step)?;
    }
    writeln!(output)?;
    output.flush()?;
    Ok(())
}

fn cli() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [command] = args.as_slice() else {
        return Err(HELP.into());
    };
    if command == "--help" || command == "-h" {
        println!("{HELP}");
        return Ok(());
    }
    if !matches!(
        command.as_str(),
        "run" | "map" | "rps" | "metatime" | "propagate"
    ) {
        return Err(HELP.into());
    }
    let mut stdout = io::stdout().lock();
    for (index, line) in io::stdin().lock().lines().enumerate() {
        let line = line?;
        if !line.trim().is_empty() {
            process(command, &line, &mut stdout)
                .map_err(|error| format!("line {}: {error}", index + 1))?;
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    match cli() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
