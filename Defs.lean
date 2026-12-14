module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Coloring
public import Mathlib.Data.Finite.Defs

@[expose] public section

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

end BaileyCameronPraegerSchneider200710726P83

end
