# OpenAI Navier–Stokes bridge (Lean 4.34.0-rc2)

A separate Lake project. It imports OpenAI's `NavierStokesAndEuler` at commit `8937a8f4`, which pins Mathlib `85e3a25e`, and proves that OpenAI's blowup flow is a global solution of Navier–Stokes in emergent time. The Leray hypothesis is not needed.

- `OpenAIBridge/EmergentTime.lean`: a Mathlib-only port of `lean/mathlib/Unification/EmergentNavierStokes.lean`, in pointwise form.
- `OpenAIBridge/Flow.lean`: the peak speed is continuous, and OpenAI's flow is global in emergent time under any power lower bound with exponent `α ≥ 1/3`.
- `OpenAIBridge/Rate.lean`: near `t = 1`, `u(t, 0) = j (1 − t)^{-(1/2+h)} e₃`, extracted from OpenAI's construction.
- `OpenAIBridge/Unconditional.lean`: the unconditional theorem, with the emergent equation in closed form.

Build from the repository root with `tools/check-openai-bridge.sh`, or here with `lake exe cache get && lake build`. Details: `docs/OPENAI_NAVIER_STOKES_BRIDGE.md`.
