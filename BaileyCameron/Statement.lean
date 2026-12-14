module

public import Mathlib

@[expose] public section

/-!
# Chromatic Number of Diagonal Graphs (`arXiv:2007.10726v2`, Problem 8.3)

Source: R. A. Bailey, Peter J. Cameron, Cheryl E. Praeger, and Csaba Schneider, "The geometry of
diagonal groups", *Transactions of the American Mathematical Society* 375 (2022), 5259–5311
(`doi:10.1090/tran/8507`; preprint `arXiv:2007.10726v2`, Section 8, PDF page 48):

> **Problem 8.3.** Investigate the chromatic number `χ(T, m)` of the diagonal graph `Γ_D(T, m)`
> if `m` is even and `T` has no complete mapping. In particular, either show that the bound in
> Theorem 7.5(b) is always attained (as we noted, this is true for `T = C₂`) or improve this bound.

Theorem 7.5(b) (PDF page 46): if `m` is even, then `χ(T, m) ≤ χ(T, 2)`.

The same dichotomy appears as an explicit conjecture in R. A. Bailey and P. J. Cameron, "The
diagonal graph", *Journal of the Ramanujan Mathematical Society* 36 (2021), 353–361
(`arXiv:2101.02451v1`, end of Section 6): the bound "is attained for all even `m`".

The main negative resolution `theorem bound_not_always_attained : ¬ BoundAlwaysAttained` is proved
in `BaileyCameron/Proof.lean`.
-/

namespace BaileyCameronPraegerSchneider200710726P83

/-- The diagonal graph `Γ_D(T, m)` (`arXiv:2007.10726v2`, Section 7.1, PDF page 42). Vertices are
the `m`-tuples `[t₁, …, t_m]` over the group `T`. Such a tuple "is joined to all vertices obtained
by changing one of the coordinates, and to all vertices `[x t₁, …, x t_m]` for `x ∈ T`, `x ≠ 1`".
`SimpleGraph.fromRel r` has `Adj t s ↔ t ≠ s ∧ (r t s ∨ r s t)`; for distinct `t`, `s` the first
disjunct below says they differ in exactly one coordinate and the second says `s = x • t` with
`x ≠ 1`. -/
def diagGraph (T : Type) [Group T] (m : ℕ) : SimpleGraph (Fin m → T) :=
  SimpleGraph.fromRel fun t s =>
    (∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : T, ∀ i, s i = x * t i)

/-- `T` has a complete mapping (Section 7.2, Definition 7.3, PDF page 45): a bijection
`φ : T → T` for which `x ↦ x · φ(x)` is also a bijection. -/
def HasCompleteMapping (T : Type) [Group T] : Prop :=
  ∃ φ : T → T, Function.Bijective φ ∧ Function.Bijective fun x => x * φ x

/-- "The bound in Theorem 7.5(b) is always attained" (Problem 8.3): for every finite group `T`
with no complete mapping and every even `m ≥ 2`, `χ(Γ_D(T, m)) = χ(Γ_D(T, 2))`. -/
def BoundAlwaysAttained : Prop :=
  ∀ (T : Type) [Group T] [Finite T] (m : ℕ), Even m → 2 ≤ m → ¬ HasCompleteMapping T →
    (diagGraph T m).chromaticNumber = (diagGraph T 2).chromaticNumber

end BaileyCameronPraegerSchneider200710726P83

end
