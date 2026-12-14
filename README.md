# Chromatic Numbers of Diagonal Graphs Without Complete Mappings: Resolving the Dichotomy in Problem 8.3 of Bailey, Cameron, Praeger, and Schneider

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.24638734](https://doi.org/10.5281/zenodo.24638734)  
**Source Problem:** [arXiv:2007.10726](https://arxiv.org/abs/2007.10726)  
**Read:** [Overview](SKETCH.pdf) · [Research Note](NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

In their study of the geometry of diagonal groups (Trans. Amer. Math. Soc. 375 (2022), 5259-5311, Problem 8.3; arXiv:2007.10726), Bailey, Cameron, Praeger, and Schneider asked for the chromatic number chi(Gamma_D(T, m)) of the diagonal graph Gamma_D(T, m) when m >= 2 is even and the finite group T has no complete mapping—specifically, whether the upper bound chi(Gamma_D(T, m)) <= chi(Gamma_D(T, 2)) of their Theorem 7.5(b) is always attained (as holds for T = C_2), or whether it can be strictly improved; in a companion paper (J. Ramanujan Math. Soc. 36 (2021), Section 6; arXiv:2101.02451), Bailey and Cameron conjectured that equality holds for all even m. We resolve the dichotomy of Problem 8.3 in the direction of strict improvement and refute the even-m equality conjecture. Already for T = C_4 (where chi(Gamma_D(C_4, 2)) = 6), an explicit 256-entry proper 5-coloring of Gamma_D(C_4, 4) combined with the folding homomorphism of Theorem 7.6 and an autotopy parity obstruction on n-ary quasigroups of order 4 yields chi(Gamma_D(C_4, m)) = 5 for every even m >= 4. Moreover, when 4 divides |T| and T is not isomorphic to C_4, the Hall-Paige obstruction disappears altogether at m = 4: we prove the complete classification that for every finite group T and every even m >= 4, chi(Gamma_D(T, m)) = |T| if and only if |T| is not congruent to 2 (mod 4) and T is not isomorphic to C_4. When |T| is congruent to 2 (mod 4), a parity-walk invariant forces chi(Gamma_D(T, m)) >= |T| + 1 for all even m >= 2; for both groups of order 6 (C_6 and S_3), we determine chi(Gamma_D(T, 2)) = 8 and chi(Gamma_D(T, m)) = 7 for every even m >= 4.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 13 Lean modules (5,247 lines total), including the 50-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (50 lines, SHA-256 `d887d6f941ae4ce7…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `BaileyCameronPraegerSchneider200710726P83.bound_not_always_attained` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `BaileyCameronPraegerSchneider200710726P83.diagGraph` | Diagonal graph Γ_D(T, m) on vertex set T^m with single-coordinate-change and left-diagonal-shift edges (arXiv:2007.10726v2, Section 7.1) |
| `BaileyCameronPraegerSchneider200710726P83.HasCompleteMapping` | Existence of a complete mapping φ : T → T such that both φ and x ↦ x · φ(x) are bijections (Section 7.2, Definition 7.3) |
| `BaileyCameronPraegerSchneider200710726P83.BoundAlwaysAttained` | Attainment branch of Problem 8.3: ∀ finite group T without a complete mapping and even m ≥ 2, χ(Γ_D(T, m)) = χ(Γ_D(T, 2)) |
| `BaileyCameronPraegerSchneider200710726P83.bound_not_always_attained` | Negative resolution of the dichotomy in Problem 8.3 (Theorem 1.1 witness at T = C_4, m = 4: χ(Γ_D(C_4, 4)) ≤ 5 < 6 ≤ χ(Γ_D(C_4, 2))) |
| `BaileyCameronPraegerSchneider200710726P83.AllEven.bound_fails_for_every_even` | Strict improvement χ(Γ_D(C_4, m)) ≤ 5 < 6 = χ(Γ_D(C_4, 2)) for every even m ≥ 4 via Theorem 7.6 folding |
| `BaileyCameronPraegerSchneider200710726P83.c4_four_chromaticNumber_eq_five` | Exact chromatic number χ(Γ_D(C_4, 4)) = 5 (Proposition 3.2 / Clebsch graph obstruction) |
| `BaileyCameronPraegerSchneider200710726P83.chromaticNumber_C6_even_ge_four` | Exact value χ(Γ_D(C_6, m)) = 7 for all even m ≥ 4 (Theorem 1.2) |
| `BaileyCameronPraegerSchneider200710726P83.chromaticNumber_S3_even_ge_four` | Exact value χ(Γ_D(S_3, m)) = 7 for all even m ≥ 4 (Theorem 1.2) |
| `BaileyCameronPraegerSchneider200710726P83.chromaticNumber_of_syl2_C8` | Clique-bound collapse χ(Γ_D(T, m)) = |T| for all m ≥ 3 whenever Syl_2(T) ≅ C_8 (Theorem 1.3) |
| `BaileyCameronPraegerSchneider200710726P83.chromaticNumber_C12_ge_three` | Clique-bound collapse χ(Γ_D(C_12, m)) = 12 for all m ≥ 3 (Theorem 1.3 base case for Syl_2(T) ≅ C_4) |

**Scope:** Proves ¬ BoundAlwaysAttained: there exists a finite group T without a complete mapping (T = C_4) and an even integer m >= 2 (m = 4) such that chi(Gamma_D(T, m)) != chi(Gamma_D(T, 2)) (specifically chi(Gamma_D(C_4, 4)) <= 5 < 6 <= chi(Gamma_D(C_4, 2))). Checked using only standard Lean axioms (propext, Quot.sound, Classical.choice). Companion modules under BaileyCameron/ additionally mechanize specification anchors, chi(Gamma_D(C_4, m)) <= 5 for all even m >= 4, chi(Gamma_D(C_4, 4)) = 5, the |T| ≡ 2 (mod 4) obstruction, exact values for C_6 and S_3, clique-bound collapse for every group with Syl_2(T) ≅ C_8, and C_12.

**Mechanization boundary:** The main negative resolution ¬ BoundAlwaysAttained (via T = C_4, m = 4) is verified in Challenge.lean / Solution.lean by lake build and Comparator (–paranoid) using only standard Lean axioms. Companion modules under BaileyCameron/ additionally mechanize source-paper specification anchors (SpecSanity.lean), the all-even C_4 upper bound and general |T| ≡ 2 (mod 4) lower bound (AllEven.lean), exact χ(Γ_D(C_4, 4)) = 5 (ExactChi5.lean), χ(Γ_D(C_8, 4)) = 8 (C8CliqueBound.lean), and exact sequences for C_6, S_3, Syl_2(T) ≅ C_8, and C_12 (CompleteTheory.lean). Three further results in NOTE.pdf remain prose-only: the lower bound χ(Γ_D(C_4, m)) ≥ 5 for even m ≥ 6 (via Krotov-Potapov 2009), the general K ⋊ C_4 (|K| ≥ 3 odd) fiber lift, and the doubling construction for Syl_2(T) ≅ C_{2^k} with k ≥ 4.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Classical.choice`, `Quot.sound`). |
| Static anti-cheating scan | PASS (`files=13 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `d887d6f941ae4ce7…`, `Defs.lean` `e63e687e361af70a…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_full.py`](scripts/verify_full.py) (finite/numerical checks accompanying the paper proof, not a formal proof; Python 3 standard library only). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Standard library only (no third-party packages required).

```bash
git clone https://github.com/linh-math-proofs/bailey-cameron-diagonal-graphs
cd bailey-cameron-diagonal-graphs
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms BaileyCameronPraegerSchneider200710726P83.bound_not_always_attained'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 scripts/verify_full.py
```

## Repository layout

| path | what |
|---|---|
| [`SKETCH.pdf`](SKETCH.pdf) / [`SKETCH.tex`](SKETCH.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`NOTE.pdf`](NOTE.pdf) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`BaileyCameron/AllEven.lean`](BaileyCameron/AllEven.lean), [`BaileyCameron/C8CliqueBound.lean`](BaileyCameron/C8CliqueBound.lean), [`BaileyCameron/CompleteTheory.lean`](BaileyCameron/CompleteTheory.lean), [`BaileyCameron/ExactChi5.lean`](BaileyCameron/ExactChi5.lean), [`BaileyCameron/Proof.lean`](BaileyCameron/Proof.lean), [`BaileyCameron/SpecSanity.lean`](BaileyCameron/SpecSanity.lean), +4 more | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_full.py`](scripts/verify_full.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_bailey_cameron_diagonal_graphs,
  author       = {Linh V. H. Le},
  title        = {Chromatic Numbers of Diagonal Graphs Without Complete Mappings: Resolving the Dichotomy in Problem 8.3 of Bailey, Cameron, Praeger, and Schneider},
  year         = {2026},
  doi          = {10.5281/zenodo.24638734},
  url          = {https://doi.org/10.5281/zenodo.24638734}
}
```
