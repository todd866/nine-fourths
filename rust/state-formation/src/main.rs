//! JSON command-line interface for the state formation experiments.

use std::io::{self, Write};
use std::str::FromStr;

use serde::Serialize;
use state_formation::{Equilibrium, Model, State, run_sweep, run_warnings};

const USAGE: &str =
    "Usage: state-formation [sweep [REFINEMENT] | warnings [SEED] | trace TAU [DT [STEPS]]]";
const DEFAULT_SEED: u64 = 20261207;

#[derive(Serialize)]
struct Trace {
    tightness: f64,
    dt: f64,
    equilibrium: Equilibrium,
    states: Vec<State>,
}

fn parse<T: FromStr>(argument: Option<&String>, default: T) -> Result<T, String> {
    match argument {
        None => Ok(default),
        Some(value) => value
            .parse()
            .map_err(|_| format!("invalid argument: {value}")),
    }
}

fn emit(value: &impl Serialize) -> Result<(), Box<dyn std::error::Error>> {
    let mut stdout = io::BufWriter::new(io::stdout().lock());
    serde_json::to_writer(&mut stdout, value)?;
    writeln!(stdout)?;
    stdout.flush()?;
    Ok(())
}

fn run(args: &[String]) -> Result<(), Box<dyn std::error::Error>> {
    match args.first().map(String::as_str) {
        None => emit(&run_sweep(1)?),
        Some("sweep") if args.len() <= 2 => emit(&run_sweep(parse(args.get(1), 1)?)?),
        Some("warnings") if args.len() <= 2 => {
            emit(&run_warnings(parse(args.get(1), DEFAULT_SEED)?)?)
        }
        Some("trace") if (2..=4).contains(&args.len()) => {
            let tightness = args[1].parse()?;
            let dt: f64 = parse(args.get(2), 0.02)?;
            let steps: usize = parse(args.get(3), 1000)?;
            if !dt.is_finite() || dt <= 0.0 || !(1..=100_000).contains(&steps) {
                return Err(
                    "trace requires a finite positive step size and 1 to 100000 steps".into(),
                );
            }
            let model = Model::new(tightness)?;
            let mut state = Model::INITIAL;
            let mut states = Vec::with_capacity(steps + 1);
            states.push(state);
            for _ in 0..steps {
                state = model.step(state, dt)?;
                states.push(state);
            }
            emit(&Trace {
                tightness,
                dt,
                equilibrium: model.equilibrium(),
                states,
            })
        }
        Some("-h" | "--help") if args.len() == 1 => {
            println!("{USAGE}");
            Ok(())
        }
        _ => Err(USAGE.into()),
    }
}

fn main() -> std::process::ExitCode {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if let Err(error) = run(&args) {
        eprintln!("state-formation: {error}");
        std::process::ExitCode::FAILURE
    } else {
        std::process::ExitCode::SUCCESS
    }
}
