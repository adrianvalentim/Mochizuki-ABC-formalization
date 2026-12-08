# Agent Guidelines for `Mochizuki-ABC-formalization`

When working on this repository:

- **Verification bar:** Never introduce `sorry` or custom axioms. Register new key theorems under `#audit_abc` in `lean/ABCAudit.lean` (or `lean/compare/iutlean/Audit.lean`) and verify `lake build` passes cleanly before concluding Lean changes.
- **Target integrity:** Do not weaken `MochizukiABC.ABC` (`lean/MochizukiABC/Statement.lean`) or `Iut.Cor312VariantHolds`, and do not modify `pdf/`. Keep every unproved mathematical assumption explicit as a theorem hypothesis.
- **Documentation accuracy:** Keep audited declaration counts, module counts, and relative links in `README.md`, `lean/README.md`, and audit reports accurate. Use `\mathrm{...}` or `\text{...}` instead of `\operatorname{...}` in Markdown math for GitHub MathJax compatibility.
- **Attribution:** Record commit hashes, integration notes, and upstream licenses in `lean/SOURCES.md` whenever integrating external Lean code.
