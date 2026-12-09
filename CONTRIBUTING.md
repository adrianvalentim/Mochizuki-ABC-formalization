# Contributing

Pull requests, proof improvements, bug reports, and mathematical discussions are very welcome.
Whether you are tackling one of the open paths in [`RESEARCH_DIRECTIONS.md`](RESEARCH_DIRECTIONS.md),
simplifying an existing Lean proof, integrating another community formalization, or improving the
documentation, please follow the guidelines below.

## What makes a valid proof contribution

This repository enforces a strict **zero-`sorry`, standard-axioms-only** verification bar:

1. **No `sorry` and no custom axioms:** Every theorem you add or modify must compile cleanly and
   depend only on Lean's standard classical basis (`propext`, `Classical.choice`, `Quot.sound`).
2. **Add new declarations to the axiom audit:** Register your key theorems under `#audit_abc` in
   [`lean/ABCAudit.lean`](lean/ABCAudit.lean) (or [`lean/compare/iutlean/Audit.lean`](lean/compare/iutlean/Audit.lean)
   for the Lean 4.36 companion).
3. **Do not weaken the targets or hide hypotheses:**
   - Do not modify [`lean/MochizukiABC/Statement.lean`](lean/MochizukiABC/Statement.lean)
     (`MochizukiABC.ABC`) or weaken `Iut.Cor312VariantHolds`.
   - Any unproved mathematical assumption must appear explicitly as a theorem hypothesis—never as an
     `axiom` or inside an opaque wrapper.
4. **Do not modify `pdf/`:** The files in `pdf/` are unmodified primary-source copies of
   Mochizuki's papers.
5. **Respect upstream licenses:** When porting or integrating external Lean formalizations, record
   the commit hash, integration notes, and license in [`lean/SOURCES.md`](lean/SOURCES.md).

## Local build & verification

Before opening a PR, run the build and axiom audit locally from the repository root:

```sh
# Main Lean 4.32.0 build + #audit_abc
cd lean
lake exe cache get
lake build

# Optional kernel replay for modified modules (example)
lake env leanchecker MochizukiABC.StepXIAudit
```

If your PR touches `lean/compare/iutlean/`:

```sh
cd lean/compare/iutlean
lake exe cache get
lake build
```

For quick iteration on the arithmetic target alone:

```sh
cd lean
lake build +MochizukiABC.Arithmetic
```

## Documentation guidelines

- Keep counts (module counts, audited declaration counts) and relative file links accurate across
  `README.md`, `lean/README.md`, and any audit report you update.
- For GitHub MathJax compatibility, avoid `\operatorname{...}` in Markdown math—use
  `\mathrm{...}` or `\text{...}` instead.

## Where to start

- For a proof, proposed repair, or counterexample, choose the claim you want to test in the [research directions](RESEARCH_DIRECTIONS.md). Each direction gives a first calculation or lemma and explains what a successful result would establish.
- Detailed theorem map and entry points: [`lean/README.md`](lean/README.md)
- Formal audit of IUT III, Step (xi): [`STEP_XI_AUDIT.md`](STEP_XI_AUDIT.md)
- Survey of external Lean formalizations: [`lean/SOURCES.md`](lean/SOURCES.md)
