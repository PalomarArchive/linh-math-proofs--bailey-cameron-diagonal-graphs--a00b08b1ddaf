# Review guide: Chromatic Numbers of Diagonal Graphs Without Complete Mappings: Resolving the Dichotomy in Problem 8.3 of Bailey, Cameron, Praeger, and Schneider

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`NOTE.pdf`](NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.24638734](https://doi.org/10.5281/zenodo.24638734)
- **Source problem:** [arXiv:2007.10726](https://arxiv.org/abs/2007.10726)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 50 | `d887d6f941ae4ce70a3f8100f3f06d5f2761b2a25918c45e735b5f04d460bcea` |
| [`Defs.lean`](Defs.lean) | 31 | `e63e687e361af70a3335dac874913793bbe3be9cb98b8808729c97183aee9673` |
| [`comparator.json`](comparator.json) | 13 | `9270aeeb65a3e2030bae43b516ce3ca93d85f09d2e4d459684711f1c0e635e5b` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `BaileyCameronPraegerSchneider200710726P83.bound_not_always_attained`
- **Permitted axioms:** `propext, Classical.choice, Quot.sound`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Coloring
public import Mathlib.Data.Finite.Defs

@[expose] public section

/-!
# Chromatic Number of Diagonal Graphs (`arXiv:2007.10726v2`, Problem 8.3)

Source: R. A. Bailey, Peter J. Cameron, Cheryl E. Praeger, and Csaba Schneider, "The geometry of
diagonal groups", *Transactions of the American Mathematical Society* 375 (2022), 5259–5311
(`doi:10.1090/tran/8507`; preprint `arXiv:2007.10726v2`, Section 8, Problem 8.3):

> **Problem 8.3.** Investigate the chromatic number `χ(T, m)` of the diagonal graph `Γ_D(T, m)`
> if `m` is even and `T` has no complete mapping. In particular, either show that the bound in
> Theorem 7.5(b) is always attained (as we noted, this is true for `T = C₂`) or improve this bound.

Theorem 7.5(b): if `m` is even, then `χ(T, m) ≤ χ(T, 2)`.
-/

namespace BaileyCameronPraegerSchneider200710726P83

/-- The diagonal graph `Γ_D(T, m)` (`arXiv:2007.10726v2`, Section 7.1). Vertices are the
`m`-tuples `[t₁, …, t_m]` over the group `T`; two distinct tuples are adjacent iff they differ in
a single coordinate or one is a left diagonal translate `x • t` of the other (`x ≠ 1`). -/
def diagGraph (T : Type) [Group T] (m : ℕ) : SimpleGraph (Fin m → T) :=
  SimpleGraph.fromRel fun t s =>
    (∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : T, ∀ i, s i = x * t i)

/-- `T` has a complete mapping (`arXiv:2007.10726v2`, Section 7.2, Definition 7.3): a bijection
`φ : T → T` for which `x ↦ x * φ(x)` is also a bijection. -/
def HasCompleteMapping (T : Type) [Group T] : Prop :=
  ∃ φ : T → T, Function.Bijective φ ∧ Function.Bijective fun x => x * φ x

/-- "The bound in Theorem 7.5(b) is always attained" (Problem 8.3): for every finite group `T`
with no complete mapping and every even `m ≥ 2`, `χ(Γ_D(T, m)) = χ(Γ_D(T, 2))`. -/
def BoundAlwaysAttained : Prop :=
  ∀ (T : Type) [Group T] [Finite T] (m : ℕ), Even m → 2 ≤ m → ¬ HasCompleteMapping T →
    (diagGraph T m).chromaticNumber = (diagGraph T 2).chromaticNumber

/-- Negative resolution of the dichotomy in Problem 8.3: the bound `χ(T, m) ≤ χ(T, 2)` of
Theorem 7.5(b) is not always attained. -/
theorem bound_not_always_attained : ¬ BoundAlwaysAttained := by
  sorry

end BaileyCameronPraegerSchneider200710726P83

end
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Proves ¬ BoundAlwaysAttained: there exists a finite group T without a complete mapping (T = C_4) and an even integer m >= 2 (m = 4) such that chi(Gamma_D(T, m)) != chi(Gamma_D(T, 2)) (specifically chi(Gamma_D(C_4, 4)) <= 5 < 6 <= chi(Gamma_D(C_4, 2))). Checked using only standard Lean axioms (propext, Quot.sound, Classical.choice). Companion modules under BaileyCameron/ additionally mechanize specification anchors, chi(Gamma_D(C_4, m)) <= 5 for all even m >= 4, chi(Gamma_D(C_4, 4)) = 5, the |T| ≡ 2 (mod 4) obstruction, exact values for C_6 and S_3, clique-bound collapse for every group with Syl_2(T) ≅ C_8, and C_12.
- **Mechanization boundary:** The main negative resolution ¬ BoundAlwaysAttained (via T = C_4, m = 4) is verified in Challenge.lean / Solution.lean by lake build and Comparator (–paranoid) using only standard Lean axioms. Companion modules under BaileyCameron/ additionally mechanize source-paper specification anchors (SpecSanity.lean), the all-even C_4 upper bound and general |T| ≡ 2 (mod 4) lower bound (AllEven.lean), exact χ(Γ_D(C_4, 4)) = 5 (ExactChi5.lean), χ(Γ_D(C_8, 4)) = 8 (C8CliqueBound.lean), and exact sequences for C_6, S_3, Syl_2(T) ≅ C_8, and C_12 (CompleteTheory.lean). Three further results in NOTE.pdf remain prose-only: the lower bound χ(Γ_D(C_4, m)) ≥ 5 for even m ≥ 6 (via Krotov-Potapov 2009), the general K ⋊ C_4 (|K| ≥ 3 odd) fiber lift, and the doubling construction for Syl_2(T) ≅ C_{2^k} with k ≥ 4.
- **Statement divergences from source paper:** None; Challenge.lean formalizes the exact definitions of Gamma_D(T, m), HasCompleteMapping, and BoundAlwaysAttained from Problem 8.3 and Theorem 7.5(b) of arXiv:2007.10726v2.

## 3. Proof architecture and module map

Challenge.lean fixes the standalone specification (diagGraph, HasCompleteMapping, BoundAlwaysAttained, and target theorem bound_not_always_attained) using narrow Mathlib imports. Defs.lean exposes the identical definitions for proof modules. Solution.lean proves bound_not_always_attained on C_4 = Multiplicative (ZMod 4) by establishing no_complete_mapping_C4 via the group-element product invariant, proving Γ_D(C_4, 2) is not 5-colorable by pigeonhole plus product invariance, and certifying an explicit base-5-packed 256-entry proper 5-coloring of Γ_D(C_4, 4) via kernel reduction. The BaileyCameron/ library preserves the full companion formalization (Statement, Proof, AllEven, ExactChi5, C8CliqueBound, CompleteTheory, SpecSanity).

Total Lean source: **13 modules** (**5,247 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`BaileyCameron/AllEven.lean`](BaileyCameron/AllEven.lean) | 731 | All Even Dimensions `m ≥ 4` for `C₄` and the General `\|T\| ≡ 2 (mod 4)` Obstruction — `tblN` (L30), `colF` (L34), `colF_lt` (L37), `chk1` (L41), `chk2` (L44), `chk3` (L47), +46 more |
| [`BaileyCameron/C8CliqueBound.lean`](BaileyCameron/C8CliqueBound.lean) | 778 | Clique-Bound Collapse at `T = C₈`, `m = 4`: `χ(Γ_D(C₈, 4)) = 8 = \|C₈\|` — `C8` (L23), `prod_C8_ne_one` (L25), `no_complete_mapping_C8` (L27), `prod_eq_of_injOn_C8` (L36), `not_colorable_eight_m2` (L47), `qtbl` (L92), +20 more |
| [`BaileyCameron/CompleteTheory.lean`](BaileyCameron/CompleteTheory.lean) | 1544 | Unified Formal Theory & Exact Chromatic Sequences (`arXiv:2007.10726v2`, Problem 8.3) — `adj_of_rel` (L41), `card_le_chromaticNumber` (L48), `not_colorable_of_lt_card` (L61), `fold` (L70), `fold_zero` (L73), `fold_succ` (L76), +57 more |
| [`BaileyCameron/ExactChi5.lean`](BaileyCameron/ExactChi5.lean) | 934 | Exact Chromatic Number `χ(Γ_D(C₄, 4)) = 5` (`arXiv:2007.10726v2`, Problem 8.3) — `c4_even_ge_four_colorable_five` (L376), `not_c4_four_colorable_four` (L878), `c4_four_chromaticNumber_eq_five` (L912), `ExactChi5.bound_not_always_attained` (L921) |
| [`BaileyCameron/Proof.lean`](BaileyCameron/Proof.lean) | 215 | Disproof of `BoundAlwaysAttained` (`arXiv:2007.10726v2`, Problem 8.3) — `C4` (L35), `prod_C4_ne_one` (L38), `no_complete_mapping_C4` (L41), `prod_eq_of_injOn` (L53), `not_colorable_five` (L64), `tblN` (L120), +14 more |
| [`BaileyCameron/SpecSanity.lean`](BaileyCameron/SpecSanity.lean) | 528 | Specification Sanity & Source-Paper Anchor Theorems (`arXiv:2007.10726v2`) — `anchor1_c2_two_eq_top` (L49), `anchor1_c2_two_chromaticNumber` (L76), `anchor2_not_hasCompleteMapping_c2` (L109), `anchor2_hasCompleteMapping_c3` (L115), `anchor3_colorable_two_of_hasCompleteMapping` (L162), `anchor4_odd_three_coloring` (L218), +5 more |
| [`BaileyCameron/Statement.lean`](BaileyCameron/Statement.lean) | 53 | Chromatic Number of Diagonal Graphs (`arXiv:2007.10726v2`, Problem 8.3) — `diagGraph` (L36), `HasCompleteMapping` (L42), `BoundAlwaysAttained` (L47) |
| [`BaileyCameron.lean`](BaileyCameron.lean) | 10 | Supporting module |
| [`Challenge.lean`](Challenge.lean) | 50 | Chromatic Number of Diagonal Graphs (`arXiv:2007.10726v2`, Problem 8.3) — `diagGraph` (L28), `HasCompleteMapping` (L34), `BoundAlwaysAttained` (L39), `bound_not_always_attained` (L45) |
| [`Defs.lean`](Defs.lean) | 31 | `diagGraph` (L14), `HasCompleteMapping` (L20), `BoundAlwaysAttained` (L25) |
| [`Solution.lean`](Solution.lean) | 206 | Disproof of `BoundAlwaysAttained` (`arXiv:2007.10726v2`, Problem 8.3) — `C4` (L30), `prod_C4_ne_one` (L33), `no_complete_mapping_C4` (L36), `prod_eq_of_injOn` (L48), `not_colorable_five` (L59), `tblN` (L113), +13 more |
| [`platter/LiveCheck.lean`](platter/LiveCheck.lean) | 55 | 1-Click Zero-Import Check: Diagonal Graph Disproof (Bailey–Cameron–Praeger–Schneider Problem 8.3) — `C4` (L11), `all4` (L12), `add4` (L13), `bij4` (L16), `c4_no_complete_mapping` (L19), `c4_m2_alpha_le_3` (L24), +3 more |
| [`platter/PlaygroundZeroImport.lean`](platter/PlaygroundZeroImport.lean) | 112 | Resolving the Dichotomy in Problem 8.3 (Bailey–Cameron–Praeger–Schneider, Zero-Import Lean 4) — `C4` (L12), `V2` (L13), `V4` (L14), `p4` (L16), `all4` (L17), `all5` (L18), +26 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=13 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_full.py`](scripts/verify_full.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms BaileyCameronPraegerSchneider200710726P83.bound_not_always_attained'
```
