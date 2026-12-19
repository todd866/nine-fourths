# Phase logic demo

Interactive page that shows how all sixteen two-input Boolean rules can be read from coupled phase oscillators. Eight rules are **rotation** gates (phase addition, with an optional half turn); eight are **locking** gates (a threshold on summed phasors). The page also plots the Adler locking tongue, relative-phase slip, and an XOR pyramid (Pascal’s triangle mod 2) built from oscillator gates—which blurs when coupling falls below the locking threshold.

## Open the page

From this directory, open `index.html` in a browser (double-click or `file://` URL). No server or build step is required for viewing. The page loads `phase_logic.browser.js`, a classic-script bundle generated from `phase_logic.js` so it works under `file://` (ES module imports are blocked there).

To refresh the browser bundle after editing the core:

```bash
node checks/phase_logic/build_browser.mjs
```

## Run the tests

From the repository root:

```bash
node --test checks/phase_logic/test_phase_logic.mjs
```

## Credit

Inspired by the [“opmap” binary-operation atlas by rpborkowski](https://tempolux.life/opmap); nothing on the page is copied from it. Work claim: [nine-fourths issue #301](https://github.com/todd866/nine-fourths/issues/301).