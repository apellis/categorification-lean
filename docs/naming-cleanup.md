# Naming cleanup

A deferred maintenance item, to be done in one pass rather than piecemeal: renaming
modules low in the import graph rebuilds most of the library, so the renames are batched into
a single change.

Names of declarations and modules should describe the mathematics (AGENTS.md, "Lean
engineering"). Source locators belong in docstrings, where they are required, and not in names:
they go stale when a source is renumbered between versions.

## Scope

1. **Theorem numbers in declaration names.** About 190 declarations, for example
   `lemma_5_4_i`, `lemma_5_4_iii_printed_false`, `thm_3_17`, `prop_2_5_sl2`, `cor_3_16_f`
   (Khovanov–Lauda I–III, crystals, quantum groups). Rename by content; keep the locator in the
   docstring.
2. **Theorem numbers in module names.** 38 files, for example
   `WeightedKLR/RedStrands/Prop55*.lean` (Webster Prop 5.5), `Prop328*`, `Lemma39*`, `Thm317*`.
3. **Process adjectives.** About 40 declarations containing "actual" or "original", for example
   `actualMate`, `originalMateEquiv_natural`. The Webster ones (Prop 8.4 label-two calculation,
   `originalDot`) are renamed. The rest sit in `KLR/CyclotomicMixedMate/` and the Kang–Kashiwara
   Theorem 5.2 commutators in `TwoRep/`; about 1100 modules import them, so renaming them forces a
   rebuild longer than one CI job allows. Rename them together with the next toolchain bump, which
   rebuilds everything anyway (proposed names: `actualMate*` → `bicatMate*`,
   `originalMate*` → `mateTrans*`, `originalInverse` → `mateTransInv`,
   `originalMateEquiv*` → `mixedMateEquiv*`, `original{Positive,Negative}Equiv*` →
   `resIndCommutator{Pos,Neg}*`, `actualSumInv{From,To}` → `finiteSumInv{From,To}`).

## Procedure

- Regenerate the inventory at the time of the pass (the counts above were taken on 2026-11-25).
- One PR, with the old → new names listed in the commit message ("API changes: old → new").
- Update the README, the roadmaps under `docs/`, `scripts/NonVacuity.lean` and
  `scripts/AxiomAudit.lean` in the same PR, and the `\lean{...}` references in downstream
  repositories when they next bump their pin.
