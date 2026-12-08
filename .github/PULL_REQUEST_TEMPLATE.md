## Summary

<!-- Briefly describe what this PR proves, adds, or changes. -->

## Verification Checklist

- [ ] No `sorry` or custom axioms introduced (`propext`, `Classical.choice`, `Quot.sound` only).
- [ ] New key theorems are registered in `lean/ABCAudit.lean` (or `lean/compare/iutlean/Audit.lean`).
- [ ] `cd lean && lake build` succeeds locally (or `cd lean/compare/iutlean && lake build` if applicable).
- [ ] Target statements (`MochizukiABC.ABC`, `Iut.Cor312VariantHolds`) and `pdf/` are untouched.
- [ ] Documentation counts, links, and GitHub-compatible math (`\mathrm{...}`, not `\operatorname{...}`) are updated if needed.
