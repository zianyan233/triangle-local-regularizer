# A Local Regularizer for the Triangle Class

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25554470.svg)](https://doi.org/10.5281/zenodo.25554470)

This preprint answers the class-specific Open Problem 2 from Asilis, Devic, Dughmi, Sharan and Teng, COLT 2024. A fixed three-level score counts the set-valued labels actually emitted by a hypothesis that contain the queried point. All minimizing hypotheses predict correctly outside the target triangle and on its sampled cells. The resulting realizable PAC sample complexity is optimal in order.

**Problem source:** [COLT 2024 · Open Problem 2, PDF p. 4](https://proceedings.mlr.press/v247/asilis24b/asilis24b.pdf#page=4)

The same authors' [companion paper, Appendix C.2, PDF p. 30](https://proceedings.mlr.press/v247/asilis24a/asilis24a.pdf#page=30) spells out constancy on all three cells and resolves an apparent duplication in the open-problem paper. This is the intended eight-orientation class, not the separate universality question.

- [Preprint PDF](paper/main.pdf) and [LaTeX](paper/main.tex)
- [Lean core](lean/TriangleRegularization/Core.lean): `all_minimizers_correct`, `error_only_in_unhit_cell`, and `minimizer_exists`
- [Verified axiom transcript](verification/final-consumer.stdout.txt) and [kernel/source manifest](verification/kernel_manifest.json)
- [Exact Python checker](verification/exact.py)

## Verification

The two Lean modules compile under Lean 4.33.1 and the Mathlib commit pinned in `lean/lakefile.toml`, with every diagnostic treated as an error. All nine audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`, including in a fresh import. The mathematical probability argument and sample-complexity lower bound are supplied in the paper, not claimed as Lean theorems.

For a conventional clean checkout with Lean 4.33.1 and Git installed:

```sh
cd lean
lake update
lake exe cache get
LEAN_NUM_THREADS=1 lake --wfail build
lake env lean ../verification/Audit.lean
cd ..
python3 -I -B verification/exact.py
```

AI assistance was used to develop and check the work. It has not undergone peer review.
