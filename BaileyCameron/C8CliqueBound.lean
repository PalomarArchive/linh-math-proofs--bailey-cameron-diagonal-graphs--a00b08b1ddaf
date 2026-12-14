module

public import BaileyCameron.Statement

@[expose] public section

/-!
# Clique-Bound Collapse at `T = C₈`, `m = 4`: `χ(Γ_D(C₈, 4)) = 8 = |C₈|`

Proves that even the weakened inequality `χ(Γ_D(T, m)) > |T|` (for `T` without a complete mapping
and `m` even) fails at `T = C₈`, `m = 4`:
1. `no_complete_mapping_C8`: `C₈` has no complete mapping (`∏ x : C₈, x ≠ 1`).
2. `not_colorable_eight_m2`: `Γ_D(C₈, 2)` is not `8`-colourable (hence `9 ≤ χ(Γ_D(C₈, 2))`).
3. `colorable_eight_m4`: `Γ_D(C₈, 4)` **is** `8`-colourable via an explicit `512`-coset witness
   invariant under `⟨(0, 2, 6, 0), (0, 0, 4, 4)⟩` and factored through
   `(t₀, t₁ + t₂ + t₃, t₁ mod 2, t₃ mod 4) ∈ Fin 8 × Fin 8 × Fin 2 × Fin 4`.
4. `chromaticNumber_C8_m4`: `(diagGraph C8 4).chromaticNumber = 8`, attaining the clique bound `|C₈| = 8`.
5. `bound_not_always_attained_C8`: independent disproof of `BoundAlwaysAttained` using `T = C₈`, `m = 4`.
-/

namespace BaileyCameronPraegerSchneider200710726P83

abbrev C8 : Type := Multiplicative (ZMod 8)

theorem prod_C8_ne_one : (∏ x : C8, x) ≠ 1 := by decide

theorem no_complete_mapping_C8 : ¬ HasCompleteMapping C8 := by
  rintro ⟨φ, hφ, hψ⟩
  have h1 : ∏ x : C8, (x * φ x) = ∏ x : C8, x :=
    Function.Bijective.prod_comp hψ (fun y => y)
  have h2 : ∏ x : C8, φ x = ∏ x : C8, x :=
    Function.Bijective.prod_comp hφ (fun y => y)
  rw [Finset.prod_mul_distrib, h2] at h1
  exact prod_C8_ne_one (mul_eq_left.mp h1)

theorem prod_eq_of_injOn_C8 (S : Finset (Fin 2 → C8)) (hS : 8 ≤ S.card) (f : (Fin 2 → C8) → C8)
    (hf : Set.InjOn f S) : ∏ t ∈ S, f t = ∏ x : C8, x := by
  have hcard : Fintype.card C8 = 8 := by decide
  have himg : S.image f = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hf]
    have h1 : (S.image f).card ≤ Fintype.card C8 := Finset.card_le_univ _
    rw [Finset.card_image_of_injOn hf] at h1
    omega
  rw [← himg, Finset.prod_image hf]

theorem not_colorable_eight_m2 : ¬ (diagGraph C8 2).Colorable 8 := by
  rintro ⟨C⟩
  have hcard : Fintype.card (Fin 8) * 7 < Fintype.card (Fin 2 → C8) := by decide
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun t => C t) hcard
  set S : Finset (Fin 2 → C8) := Finset.univ.filter (fun t => C t = c)
  have hS : 8 ≤ S.card := hc
  have hind : ∀ t ∈ S, ∀ s ∈ S, t ≠ s → ¬ (diagGraph C8 2).Adj t s := by
    intro t ht s hs _ hadj
    exact C.valid hadj (((Finset.mem_filter.mp ht).2).trans ((Finset.mem_filter.mp hs).2).symm)
  have hadj : ∀ t s : Fin 2 → C8, t ≠ s →
      ((∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : C8, ∀ i, s i = x * t i)) →
      (diagGraph C8 2).Adj t s := by
    intro t s hne h
    rw [diagGraph, SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl h⟩
  have inj0 : Set.InjOn (fun t : Fin 2 → C8 => t 0) S := by
    intro t ht s hs h
    by_contra hne
    refine hind t ht s hs hne (hadj t s hne (Or.inl ⟨1, ?_⟩))
    intro j hj; fin_cases j
    · exact h
    · exact absurd rfl hj
  have inj1 : Set.InjOn (fun t : Fin 2 → C8 => t 1) S := by
    intro t ht s hs h
    by_contra hne
    refine hind t ht s hs hne (hadj t s hne (Or.inl ⟨0, ?_⟩))
    intro j hj; fin_cases j
    · exact absurd rfl hj
    · exact h
  have inj2 : Set.InjOn (fun t : Fin 2 → C8 => (t 0)⁻¹ * t 1) S := by
    intro t ht s hs h
    by_contra hne
    refine hind t ht s hs hne (hadj t s hne (Or.inr ⟨s 0 * (t 0)⁻¹, ?_⟩))
    have h' : (t 0)⁻¹ * t 1 = (s 0)⁻¹ * s 1 := h
    intro i; fin_cases i
    · simp
    · show s 1 = s 0 * (t 0)⁻¹ * t 1
      rw [mul_assoc, h', mul_inv_cancel_left]
  have p0 := prod_eq_of_injOn_C8 S hS _ inj0
  have p1 := prod_eq_of_injOn_C8 S hS _ inj1
  have p2 := prod_eq_of_injOn_C8 S hS _ inj2
  simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib] at p2
  rw [p0, p1, inv_mul_cancel] at p2
  exact prod_C8_ne_one p2.symm

def qtbl (u0 u1 : Fin 8) (u2 : Fin 2) (u3 : Fin 4) : Fin 8 :=
  match u0.val, u1.val, u2.val, u3.val with

  | 0, 0, 0, 0 => 0
  | 0, 0, 0, 1 => 0
  | 0, 0, 0, 2 => 3
  | 0, 0, 0, 3 => 6
  | 0, 0, 1, 0 => 4
  | 0, 0, 1, 1 => 3
  | 0, 0, 1, 2 => 0
  | 0, 0, 1, 3 => 6
  | 0, 1, 0, 0 => 1
  | 0, 1, 0, 1 => 1
  | 0, 1, 0, 2 => 1
  | 0, 1, 0, 3 => 4
  | 0, 1, 1, 0 => 7
  | 0, 1, 1, 1 => 7
  | 0, 1, 1, 2 => 4
  | 0, 1, 1, 3 => 7
  | 0, 2, 0, 0 => 5
  | 0, 2, 0, 1 => 4
  | 0, 2, 0, 2 => 2
  | 0, 2, 0, 3 => 2
  | 0, 2, 1, 0 => 5
  | 0, 2, 1, 1 => 4
  | 0, 2, 1, 2 => 6
  | 0, 2, 1, 3 => 5
  | 0, 3, 0, 0 => 6
  | 0, 3, 0, 1 => 7
  | 0, 3, 0, 2 => 7
  | 0, 3, 0, 3 => 3
  | 0, 3, 1, 0 => 1
  | 0, 3, 1, 1 => 1
  | 0, 3, 1, 2 => 1
  | 0, 3, 1, 3 => 1
  | 0, 4, 0, 0 => 4
  | 0, 4, 0, 1 => 3
  | 0, 4, 0, 2 => 0
  | 0, 4, 0, 3 => 0
  | 0, 4, 1, 0 => 0
  | 0, 4, 1, 1 => 2
  | 0, 4, 1, 2 => 3
  | 0, 4, 1, 3 => 2
  | 0, 5, 0, 0 => 3
  | 0, 5, 0, 1 => 5
  | 0, 5, 0, 2 => 4
  | 0, 5, 0, 3 => 1
  | 0, 5, 1, 0 => 3
  | 0, 5, 1, 1 => 5
  | 0, 5, 1, 2 => 7
  | 0, 5, 1, 3 => 4
  | 0, 6, 0, 0 => 2
  | 0, 6, 0, 1 => 2
  | 0, 6, 0, 2 => 6
  | 0, 6, 0, 3 => 5
  | 0, 6, 1, 0 => 2
  | 0, 6, 1, 1 => 0
  | 0, 6, 1, 2 => 2
  | 0, 6, 1, 3 => 0
  | 0, 7, 0, 0 => 7
  | 0, 7, 0, 1 => 6
  | 0, 7, 0, 2 => 5
  | 0, 7, 0, 3 => 7
  | 0, 7, 1, 0 => 6
  | 0, 7, 1, 1 => 6
  | 0, 7, 1, 2 => 5
  | 0, 7, 1, 3 => 3
  | 1, 0, 0, 0 => 3
  | 1, 0, 0, 1 => 5
  | 1, 0, 0, 2 => 7
  | 1, 0, 0, 3 => 5
  | 1, 0, 1, 0 => 5
  | 1, 0, 1, 1 => 2
  | 1, 0, 1, 2 => 7
  | 1, 0, 1, 3 => 7
  | 1, 1, 0, 0 => 4
  | 1, 1, 0, 1 => 7
  | 1, 1, 0, 2 => 4
  | 1, 1, 0, 3 => 6
  | 1, 1, 1, 0 => 6
  | 1, 1, 1, 1 => 6
  | 1, 1, 1, 2 => 1
  | 1, 1, 1, 3 => 2
  | 1, 2, 0, 0 => 1
  | 1, 2, 0, 1 => 1
  | 1, 2, 0, 2 => 0
  | 1, 2, 0, 3 => 3
  | 1, 2, 1, 0 => 3
  | 1, 2, 1, 1 => 5
  | 1, 2, 1, 2 => 3
  | 1, 2, 1, 3 => 0
  | 1, 3, 0, 0 => 7
  | 1, 3, 0, 1 => 0
  | 1, 3, 0, 2 => 2
  | 1, 3, 0, 3 => 4
  | 1, 3, 1, 0 => 4
  | 1, 3, 1, 1 => 4
  | 1, 3, 1, 2 => 2
  | 1, 3, 1, 3 => 4
  | 1, 4, 0, 0 => 2
  | 1, 4, 0, 1 => 2
  | 1, 4, 0, 2 => 3
  | 1, 4, 0, 3 => 7
  | 1, 4, 1, 0 => 2
  | 1, 4, 1, 1 => 3
  | 1, 4, 1, 2 => 5
  | 1, 4, 1, 3 => 3
  | 1, 5, 0, 0 => 0
  | 1, 5, 0, 1 => 6
  | 1, 5, 0, 2 => 1
  | 1, 5, 0, 3 => 2
  | 1, 5, 1, 0 => 0
  | 1, 5, 1, 1 => 7
  | 1, 5, 1, 2 => 6
  | 1, 5, 1, 3 => 6
  | 1, 6, 0, 0 => 5
  | 1, 6, 0, 1 => 3
  | 1, 6, 0, 2 => 5
  | 1, 6, 0, 3 => 0
  | 1, 6, 1, 0 => 1
  | 1, 6, 1, 1 => 1
  | 1, 6, 1, 2 => 0
  | 1, 6, 1, 3 => 5
  | 1, 7, 0, 0 => 6
  | 1, 7, 0, 1 => 4
  | 1, 7, 0, 2 => 6
  | 1, 7, 0, 3 => 1
  | 1, 7, 1, 0 => 7
  | 1, 7, 1, 1 => 0
  | 1, 7, 1, 2 => 4
  | 1, 7, 1, 3 => 1
  | 2, 0, 0, 0 => 7
  | 2, 0, 0, 1 => 6
  | 2, 0, 0, 2 => 6
  | 2, 0, 0, 3 => 1
  | 2, 0, 1, 0 => 1
  | 2, 0, 1, 1 => 7
  | 2, 0, 1, 2 => 1
  | 2, 0, 1, 3 => 3
  | 2, 1, 0, 0 => 0
  | 2, 1, 0, 1 => 0
  | 2, 1, 0, 2 => 5
  | 2, 1, 0, 3 => 5
  | 2, 1, 1, 0 => 2
  | 2, 1, 1, 1 => 4
  | 2, 1, 1, 2 => 5
  | 2, 1, 1, 3 => 0
  | 2, 2, 0, 0 => 4
  | 2, 2, 0, 1 => 5
  | 2, 2, 0, 2 => 1
  | 2, 2, 0, 3 => 7
  | 2, 2, 1, 0 => 4
  | 2, 2, 1, 1 => 1
  | 2, 2, 1, 2 => 7
  | 2, 2, 1, 3 => 4
  | 2, 3, 0, 0 => 3
  | 2, 3, 0, 1 => 2
  | 2, 3, 0, 2 => 4
  | 2, 3, 0, 3 => 6
  | 2, 3, 1, 0 => 3
  | 2, 3, 1, 1 => 2
  | 2, 3, 1, 2 => 4
  | 2, 3, 1, 3 => 6
  | 2, 4, 0, 0 => 5
  | 2, 4, 0, 1 => 1
  | 2, 4, 0, 2 => 7
  | 2, 4, 0, 3 => 3
  | 2, 4, 1, 0 => 5
  | 2, 4, 1, 1 => 6
  | 2, 4, 1, 2 => 6
  | 2, 4, 1, 3 => 7
  | 2, 5, 0, 0 => 6
  | 2, 5, 0, 1 => 4
  | 2, 5, 0, 2 => 0
  | 2, 5, 0, 3 => 0
  | 2, 5, 1, 0 => 6
  | 2, 5, 1, 1 => 0
  | 2, 5, 1, 2 => 2
  | 2, 5, 1, 3 => 5
  | 2, 6, 0, 0 => 1
  | 2, 6, 0, 1 => 7
  | 2, 6, 0, 2 => 3
  | 2, 6, 0, 3 => 4
  | 2, 6, 1, 0 => 7
  | 2, 6, 1, 1 => 5
  | 2, 6, 1, 2 => 3
  | 2, 6, 1, 3 => 1
  | 2, 7, 0, 0 => 2
  | 2, 7, 0, 1 => 3
  | 2, 7, 0, 2 => 2
  | 2, 7, 0, 3 => 2
  | 2, 7, 1, 0 => 0
  | 2, 7, 1, 1 => 3
  | 2, 7, 1, 2 => 0
  | 2, 7, 1, 3 => 2
  | 3, 0, 0, 0 => 4
  | 3, 0, 0, 1 => 1
  | 3, 0, 0, 2 => 4
  | 3, 0, 0, 3 => 0
  | 3, 0, 1, 0 => 7
  | 3, 0, 1, 1 => 4
  | 3, 0, 1, 2 => 2
  | 3, 0, 1, 3 => 4
  | 3, 1, 0, 0 => 5
  | 3, 1, 0, 1 => 5
  | 3, 1, 0, 2 => 0
  | 3, 1, 0, 3 => 1
  | 3, 1, 1, 0 => 3
  | 3, 1, 1, 1 => 0
  | 3, 1, 1, 2 => 0
  | 3, 1, 1, 3 => 1
  | 3, 2, 0, 0 => 6
  | 3, 2, 0, 1 => 2
  | 3, 2, 0, 2 => 6
  | 3, 2, 0, 3 => 4
  | 3, 2, 1, 0 => 6
  | 3, 2, 1, 1 => 6
  | 3, 2, 1, 2 => 1
  | 3, 2, 1, 3 => 7
  | 3, 3, 0, 0 => 2
  | 3, 3, 0, 1 => 3
  | 3, 3, 0, 2 => 3
  | 3, 3, 0, 3 => 2
  | 3, 3, 1, 0 => 2
  | 3, 3, 1, 1 => 5
  | 3, 3, 1, 2 => 5
  | 3, 3, 1, 3 => 2
  | 3, 4, 0, 0 => 7
  | 3, 4, 0, 1 => 6
  | 3, 4, 0, 2 => 2
  | 3, 4, 0, 3 => 6
  | 3, 4, 1, 0 => 4
  | 3, 4, 1, 1 => 1
  | 3, 4, 1, 2 => 4
  | 3, 4, 1, 3 => 0
  | 3, 5, 0, 0 => 1
  | 3, 5, 0, 1 => 0
  | 3, 5, 0, 2 => 5
  | 3, 5, 0, 3 => 5
  | 3, 5, 1, 0 => 1
  | 3, 5, 1, 1 => 3
  | 3, 5, 1, 2 => 3
  | 3, 5, 1, 3 => 3
  | 3, 6, 0, 0 => 0
  | 3, 6, 0, 1 => 4
  | 3, 6, 0, 2 => 1
  | 3, 6, 0, 3 => 7
  | 3, 6, 1, 0 => 0
  | 3, 6, 1, 1 => 2
  | 3, 6, 1, 2 => 6
  | 3, 6, 1, 3 => 6
  | 3, 7, 0, 0 => 3
  | 3, 7, 0, 1 => 7
  | 3, 7, 0, 2 => 7
  | 3, 7, 0, 3 => 3
  | 3, 7, 1, 0 => 5
  | 3, 7, 1, 1 => 7
  | 3, 7, 1, 2 => 7
  | 3, 7, 1, 3 => 5
  | 4, 0, 0, 0 => 2
  | 4, 0, 0, 1 => 2
  | 4, 0, 0, 2 => 2
  | 4, 0, 0, 3 => 4
  | 4, 0, 1, 0 => 2
  | 4, 0, 1, 1 => 5
  | 4, 0, 1, 2 => 5
  | 4, 0, 1, 3 => 0
  | 4, 1, 0, 0 => 7
  | 4, 1, 0, 1 => 3
  | 4, 1, 0, 2 => 6
  | 4, 1, 0, 3 => 7
  | 4, 1, 1, 0 => 1
  | 4, 1, 1, 1 => 3
  | 4, 1, 1, 2 => 6
  | 4, 1, 1, 3 => 6
  | 4, 2, 0, 0 => 0
  | 4, 2, 0, 1 => 6
  | 4, 2, 0, 2 => 4
  | 4, 2, 0, 3 => 0
  | 4, 2, 1, 0 => 0
  | 4, 2, 1, 1 => 2
  | 4, 2, 1, 2 => 0
  | 4, 2, 1, 3 => 3
  | 4, 3, 0, 0 => 1
  | 4, 3, 0, 1 => 4
  | 4, 3, 0, 2 => 1
  | 4, 3, 0, 3 => 1
  | 4, 3, 1, 0 => 7
  | 4, 3, 1, 1 => 7
  | 4, 3, 1, 2 => 7
  | 4, 3, 1, 3 => 5
  | 4, 4, 0, 0 => 6
  | 4, 4, 0, 1 => 5
  | 4, 4, 0, 2 => 5
  | 4, 4, 0, 3 => 2
  | 4, 4, 1, 0 => 6
  | 4, 4, 1, 1 => 0
  | 4, 4, 1, 2 => 2
  | 4, 4, 1, 3 => 4
  | 4, 5, 0, 0 => 5
  | 4, 5, 0, 1 => 7
  | 4, 5, 0, 2 => 7
  | 4, 5, 0, 3 => 6
  | 4, 5, 1, 0 => 5
  | 4, 5, 1, 1 => 1
  | 4, 5, 1, 2 => 1
  | 4, 5, 1, 3 => 1
  | 4, 6, 0, 0 => 3
  | 4, 6, 0, 1 => 0
  | 4, 6, 0, 2 => 0
  | 4, 6, 0, 3 => 3
  | 4, 6, 1, 0 => 3
  | 4, 6, 1, 1 => 6
  | 4, 6, 1, 2 => 4
  | 4, 6, 1, 3 => 2
  | 4, 7, 0, 0 => 4
  | 4, 7, 0, 1 => 1
  | 4, 7, 0, 2 => 3
  | 4, 7, 0, 3 => 5
  | 4, 7, 1, 0 => 4
  | 4, 7, 1, 1 => 4
  | 4, 7, 1, 2 => 3
  | 4, 7, 1, 3 => 7
  | 5, 0, 0, 0 => 5
  | 5, 0, 0, 1 => 3
  | 5, 0, 0, 2 => 5
  | 5, 0, 0, 3 => 3
  | 5, 0, 1, 0 => 0
  | 5, 0, 1, 1 => 0
  | 5, 0, 1, 2 => 3
  | 5, 0, 1, 3 => 5
  | 5, 1, 0, 0 => 6
  | 5, 1, 0, 1 => 4
  | 5, 1, 0, 2 => 7
  | 5, 1, 0, 3 => 0
  | 5, 1, 1, 0 => 4
  | 5, 1, 1, 1 => 1
  | 5, 1, 1, 2 => 7
  | 5, 1, 1, 3 => 4
  | 5, 2, 0, 0 => 3
  | 5, 2, 0, 1 => 7
  | 5, 2, 0, 2 => 3
  | 5, 2, 0, 3 => 5
  | 5, 2, 1, 0 => 7
  | 5, 2, 1, 1 => 7
  | 5, 2, 1, 2 => 2
  | 5, 2, 1, 3 => 2
  | 5, 3, 0, 0 => 4
  | 5, 3, 0, 1 => 6
  | 5, 3, 0, 2 => 0
  | 5, 3, 0, 3 => 7
  | 5, 3, 1, 0 => 6
  | 5, 3, 1, 1 => 6
  | 5, 3, 1, 2 => 0
  | 5, 3, 1, 3 => 7
  | 5, 4, 0, 0 => 0
  | 5, 4, 0, 1 => 0
  | 5, 4, 0, 2 => 1
  | 5, 4, 0, 3 => 1
  | 5, 4, 1, 0 => 3
  | 5, 4, 1, 1 => 5
  | 5, 4, 1, 2 => 1
  | 5, 4, 1, 3 => 1
  | 5, 5, 0, 0 => 2
  | 5, 5, 0, 1 => 1
  | 5, 5, 0, 2 => 6
  | 5, 5, 0, 3 => 4
  | 5, 5, 1, 0 => 2
  | 5, 5, 1, 1 => 4
  | 5, 5, 1, 2 => 4
  | 5, 5, 1, 3 => 0
  | 5, 6, 0, 0 => 7
  | 5, 6, 0, 1 => 5
  | 5, 6, 0, 2 => 2
  | 5, 6, 0, 3 => 2
  | 5, 6, 1, 0 => 5
  | 5, 6, 1, 1 => 3
  | 5, 6, 1, 2 => 5
  | 5, 6, 1, 3 => 3
  | 5, 7, 0, 0 => 1
  | 5, 7, 0, 1 => 2
  | 5, 7, 0, 2 => 4
  | 5, 7, 0, 3 => 6
  | 5, 7, 1, 0 => 1
  | 5, 7, 1, 1 => 2
  | 5, 7, 1, 2 => 6
  | 5, 7, 1, 3 => 6
  | 6, 0, 0, 0 => 1
  | 6, 0, 0, 1 => 4
  | 6, 0, 0, 2 => 1
  | 6, 0, 0, 3 => 7
  | 6, 0, 1, 0 => 3
  | 6, 0, 1, 1 => 1
  | 6, 0, 1, 2 => 4
  | 6, 0, 1, 3 => 1
  | 6, 1, 0, 0 => 2
  | 6, 1, 0, 1 => 6
  | 6, 1, 0, 2 => 2
  | 6, 1, 0, 3 => 2
  | 6, 1, 1, 0 => 0
  | 6, 1, 1, 1 => 2
  | 6, 1, 1, 2 => 3
  | 6, 1, 1, 3 => 3
  | 6, 2, 0, 0 => 7
  | 6, 2, 0, 1 => 3
  | 6, 2, 0, 2 => 5
  | 6, 2, 0, 3 => 1
  | 6, 2, 1, 0 => 1
  | 6, 2, 1, 1 => 3
  | 6, 2, 1, 2 => 5
  | 6, 2, 1, 3 => 6
  | 6, 3, 0, 0 => 0
  | 6, 3, 0, 1 => 5
  | 6, 3, 0, 2 => 6
  | 6, 3, 0, 3 => 0
  | 6, 3, 1, 0 => 5
  | 6, 3, 1, 1 => 0
  | 6, 3, 1, 2 => 6
  | 6, 3, 1, 3 => 0
  | 6, 4, 0, 0 => 3
  | 6, 4, 0, 1 => 7
  | 6, 4, 0, 2 => 4
  | 6, 4, 0, 3 => 5
  | 6, 4, 1, 0 => 7
  | 6, 4, 1, 1 => 4
  | 6, 4, 1, 2 => 7
  | 6, 4, 1, 3 => 5
  | 6, 5, 0, 0 => 4
  | 6, 5, 0, 1 => 2
  | 6, 5, 0, 2 => 3
  | 6, 5, 0, 3 => 3
  | 6, 5, 1, 0 => 4
  | 6, 5, 1, 1 => 6
  | 6, 5, 1, 2 => 0
  | 6, 5, 1, 3 => 2
  | 6, 6, 0, 0 => 6
  | 6, 6, 0, 1 => 1
  | 6, 6, 0, 2 => 7
  | 6, 6, 0, 3 => 6
  | 6, 6, 1, 0 => 6
  | 6, 6, 1, 1 => 7
  | 6, 6, 1, 2 => 1
  | 6, 6, 1, 3 => 7
  | 6, 7, 0, 0 => 5
  | 6, 7, 0, 1 => 0
  | 6, 7, 0, 2 => 0
  | 6, 7, 0, 3 => 4
  | 6, 7, 1, 0 => 2
  | 6, 7, 1, 1 => 5
  | 6, 7, 1, 2 => 2
  | 6, 7, 1, 3 => 4
  | 7, 0, 0, 0 => 6
  | 7, 0, 0, 1 => 7
  | 7, 0, 0, 2 => 0
  | 7, 0, 0, 3 => 2
  | 7, 0, 1, 0 => 6
  | 7, 0, 1, 1 => 6
  | 7, 0, 1, 2 => 6
  | 7, 0, 1, 3 => 2
  | 7, 1, 0, 0 => 3
  | 7, 1, 0, 1 => 2
  | 7, 1, 0, 2 => 3
  | 7, 1, 0, 3 => 3
  | 7, 1, 1, 0 => 5
  | 7, 1, 1, 1 => 5
  | 7, 1, 1, 2 => 2
  | 7, 1, 1, 3 => 5
  | 7, 2, 0, 0 => 2
  | 7, 2, 0, 1 => 0
  | 7, 2, 0, 2 => 7
  | 7, 2, 0, 3 => 6
  | 7, 2, 1, 0 => 2
  | 7, 2, 1, 1 => 0
  | 7, 2, 1, 2 => 4
  | 7, 2, 1, 3 => 1
  | 7, 3, 0, 0 => 5
  | 7, 3, 0, 1 => 1
  | 7, 3, 0, 2 => 5
  | 7, 3, 0, 3 => 5
  | 7, 3, 1, 0 => 0
  | 7, 3, 1, 1 => 3
  | 7, 3, 1, 2 => 3
  | 7, 3, 1, 3 => 3
  | 7, 4, 0, 0 => 1
  | 7, 4, 0, 1 => 4
  | 7, 4, 0, 2 => 6
  | 7, 4, 0, 3 => 4
  | 7, 4, 1, 0 => 1
  | 7, 4, 1, 1 => 7
  | 7, 4, 1, 2 => 0
  | 7, 4, 1, 3 => 6
  | 7, 5, 0, 0 => 7
  | 7, 5, 0, 1 => 3
  | 7, 5, 0, 2 => 2
  | 7, 5, 0, 3 => 7
  | 7, 5, 1, 0 => 7
  | 7, 5, 1, 1 => 2
  | 7, 5, 1, 2 => 5
  | 7, 5, 1, 3 => 7
  | 7, 6, 0, 0 => 4
  | 7, 6, 0, 1 => 6
  | 7, 6, 0, 2 => 4
  | 7, 6, 0, 3 => 1
  | 7, 6, 1, 0 => 4
  | 7, 6, 1, 1 => 4
  | 7, 6, 1, 2 => 7
  | 7, 6, 1, 3 => 4
  | 7, 7, 0, 0 => 0
  | 7, 7, 0, 1 => 5
  | 7, 7, 0, 2 => 1
  | 7, 7, 0, 3 => 0
  | 7, 7, 1, 0 => 3
  | 7, 7, 1, 1 => 1
  | 7, 7, 1, 2 => 1
  | _, _, _, _ => 0

def toMod2 (b : Fin 8) : Fin 2 :=
  ⟨b.val % 2, Nat.mod_lt _ (by decide)⟩

def toMod4 (d : Fin 8) : Fin 4 :=
  ⟨d.val % 4, Nat.mod_lt _ (by decide)⟩

def tbl8 (a b c d : Fin 8) : Fin 8 :=
  qtbl a (a * 0 + b + c + d) (toMod2 b) (toMod4 d)

-- Check all 5 neighbour directions via quotient invariants!
-- Note: to keep kernel decide small (<= 4096 cases instead of 32768!), parameterize by
-- the quotient state (u0, s = b+c+d, p = b%2, q = d%4) and the step delta != 0:
-- 1. coord 0 change: a -> a + delta (delta != 0): changes u0 -> u0 + delta, keeps (s, p, q) fixed! (512 * 7 = 3584 cases)
theorem q_coord0 : ∀ (u0 delta u1 : Fin 8) (u2 : Fin 2) (u3 : Fin 4), delta ≠ 0 →
    qtbl u0 u1 u2 u3 ≠ qtbl (u0 + delta) u1 u2 u3 := by
  decide +kernel

-- 2. coord 1 change: b -> b + delta (delta != 0): u1 -> u1 + delta, u2 -> (u2 + delta%2)%2! (512 * 7 = 3584 cases)
def addMod2 (u2 : Fin 2) (delta : Fin 8) : Fin 2 :=
  ⟨(u2.val + delta.val) % 2, Nat.mod_lt _ (by decide)⟩

def addMod4 (u3 : Fin 4) (delta : Fin 8) : Fin 4 :=
  ⟨(u3.val + delta.val) % 4, Nat.mod_lt _ (by decide)⟩

theorem q_coord1 : ∀ (u0 u1 delta : Fin 8) (u2 : Fin 2) (u3 : Fin 4), delta ≠ 0 →
    qtbl u0 u1 u2 u3 ≠ qtbl u0 (u1 + delta) (addMod2 u2 delta) u3 := by
  decide +kernel

-- 3. coord 2 change: c -> c + delta (delta != 0): u1 -> u1 + delta, keeps u0, u2, u3 fixed! (512 * 7 = 3584 cases)
theorem q_coord2 : ∀ (u0 u1 delta : Fin 8) (u2 : Fin 2) (u3 : Fin 4), delta ≠ 0 →
    qtbl u0 u1 u2 u3 ≠ qtbl u0 (u1 + delta) u2 u3 := by
  decide +kernel

-- 4. coord 3 change: d -> d + delta (delta != 0): u1 -> u1 + delta, u3 -> (u3 + delta)%4! (512 * 7 = 3584 cases)
theorem q_coord3 : ∀ (u0 u1 delta : Fin 8) (u2 : Fin 2) (u3 : Fin 4), delta ≠ 0 →
    qtbl u0 u1 u2 u3 ≠ qtbl u0 (u1 + delta) u2 (addMod4 u3 delta) := by
  decide +kernel

-- 5. diagonal shift: (a,b,c,d) -> (x+a, x+b, x+c, x+d) (x != 0):
--    u0 -> u0 + x, u1 -> u1 + 3*x, u2 -> (u2 + x)%2, u3 -> (u3 + x)%4! (512 * 7 = 3584 cases)
theorem q_diag : ∀ (u0 u1 x : Fin 8) (u2 : Fin 2) (u3 : Fin 4), x ≠ 0 →
    qtbl u0 u1 u2 u3 ≠ qtbl (u0 + x) (u1 + x + x + x) (addMod2 u2 x) (addMod4 u3 x) := by
  decide +kernel

def val8 (x : C8) : Fin 8 := x

theorem val8_mul (x y : C8) : val8 (x * y) = val8 x + val8 y := rfl

theorem mod2_add (b delta : Fin 8) :
    toMod2 (b + delta) = addMod2 (toMod2 b) delta := by
  revert b delta; decide

theorem mod4_add (d delta : Fin 8) :
    toMod4 (d + delta) = addMod4 (toMod4 d) delta := by
  revert d delta; decide

def color8 (t : Fin 4 → C8) : Fin 8 :=
  qtbl (val8 (t 0)) (val8 (t 1) + val8 (t 2) + val8 (t 3)) (toMod2 (val8 (t 1))) (toMod4 (val8 (t 3)))

theorem color8_ne_of_rel (t s : Fin 4 → C8) (hne : t ≠ s)
    (h : (∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : C8, ∀ i, s i = x * t i)) :
    color8 t ≠ color8 s := by
  dsimp only [color8]
  rcases h with ⟨i, hi⟩ | ⟨x, hx⟩
  · fin_cases i
    · have h1 : t 1 = s 1 := hi 1 (by decide)
      have h2 : t 2 = s 2 := hi 2 (by decide)
      have h3 : t 3 = s 3 := hi 3 (by decide)
      have h0 : val8 (t 0) ≠ val8 (s 0) := fun h0 => hne (funext fun j => by fin_cases j <;> assumption)
      set delta : Fin 8 := val8 (s 0) - val8 (t 0)
      have hdel : delta ≠ 0 := sub_ne_zero.mpr h0.symm
      have hs0 : val8 (s 0) = val8 (t 0) + delta := (add_sub_cancel _ _).symm
      rw [h1, h2, h3, hs0]
      exact q_coord0 _ _ _ _ _ hdel
    · have h0 : t 0 = s 0 := hi 0 (by decide)
      have h2 : t 2 = s 2 := hi 2 (by decide)
      have h3 : t 3 = s 3 := hi 3 (by decide)
      have h1 : val8 (t 1) ≠ val8 (s 1) := fun h1 => hne (funext fun j => by fin_cases j <;> assumption)
      set delta : Fin 8 := val8 (s 1) - val8 (t 1)
      have hdel : delta ≠ 0 := sub_ne_zero.mpr h1.symm
      have hs1 : val8 (s 1) = val8 (t 1) + delta := (add_sub_cancel _ _).symm
      have hsum : val8 (s 1) + val8 (s 2) + val8 (s 3) = (val8 (t 1) + val8 (s 2) + val8 (s 3)) + delta := by
        rw [hs1]; abel
      have hm2 : toMod2 (val8 (s 1)) = addMod2 (toMod2 (val8 (t 1))) delta := by
        rw [hs1, mod2_add]
      rw [h0, h2, h3, hsum, hm2]
      exact q_coord1 _ _ _ _ _ hdel
    · have h0 : t 0 = s 0 := hi 0 (by decide)
      have h1 : t 1 = s 1 := hi 1 (by decide)
      have h3 : t 3 = s 3 := hi 3 (by decide)
      have h2 : val8 (t 2) ≠ val8 (s 2) := fun h2 => hne (funext fun j => by fin_cases j <;> assumption)
      set delta : Fin 8 := val8 (s 2) - val8 (t 2)
      have hdel : delta ≠ 0 := sub_ne_zero.mpr h2.symm
      have hs2 : val8 (s 2) = val8 (t 2) + delta := (add_sub_cancel _ _).symm
      have hsum : val8 (s 1) + val8 (s 2) + val8 (s 3) = (val8 (s 1) + val8 (t 2) + val8 (s 3)) + delta := by
        rw [hs2]; abel
      rw [h0, h1, h3, hsum]
      exact q_coord2 _ _ _ _ _ hdel
    · have h0 : t 0 = s 0 := hi 0 (by decide)
      have h1 : t 1 = s 1 := hi 1 (by decide)
      have h2 : t 2 = s 2 := hi 2 (by decide)
      have h3 : val8 (t 3) ≠ val8 (s 3) := fun h3 => hne (funext fun j => by fin_cases j <;> assumption)
      set delta : Fin 8 := val8 (s 3) - val8 (t 3)
      have hdel : delta ≠ 0 := sub_ne_zero.mpr h3.symm
      have hs3 : val8 (s 3) = val8 (t 3) + delta := (add_sub_cancel _ _).symm
      have hsum : val8 (s 1) + val8 (s 2) + val8 (s 3) = (val8 (s 1) + val8 (s 2) + val8 (t 3)) + delta := by
        rw [hs3]; abel
      have hm4 : toMod4 (val8 (s 3)) = addMod4 (toMod4 (val8 (t 3))) delta := by
        rw [hs3, mod4_add]
      rw [h0, h1, h2, hsum, hm4]
      exact q_coord3 _ _ _ _ _ hdel
  · have hx1 : val8 x ≠ 0 := by
      intro h0
      have hx' : x = 1 := h0
      subst hx'
      exact hne (funext fun j => by rw [hx j, one_mul])
    have hs0 : val8 (s 0) = val8 (t 0) + val8 x := by rw [hx 0, val8_mul, add_comm]
    have hs1 : val8 (s 1) = val8 (t 1) + val8 x := by rw [hx 1, val8_mul, add_comm]
    have hs2 : val8 (s 2) = val8 (t 2) + val8 x := by rw [hx 2, val8_mul, add_comm]
    have hs3 : val8 (s 3) = val8 (t 3) + val8 x := by rw [hx 3, val8_mul, add_comm]
    have hsum : val8 (s 1) + val8 (s 2) + val8 (s 3) =
        (val8 (t 1) + val8 (t 2) + val8 (t 3)) + val8 x + val8 x + val8 x := by
      rw [hs1, hs2, hs3]; abel
    have hm2 : toMod2 (val8 (s 1)) = addMod2 (toMod2 (val8 (t 1))) (val8 x) := by
      rw [hs1, mod2_add]
    have hm4 : toMod4 (val8 (s 3)) = addMod4 (toMod4 (val8 (t 3))) (val8 x) := by
      rw [hs3, mod4_add]
    rw [hs0, hsum, hm2, hm4]
    exact q_diag _ _ _ _ _ hx1

theorem colorable_eight_m4 : (diagGraph C8 4).Colorable 8 := by
  refine ⟨SimpleGraph.Coloring.mk color8 ?_⟩
  intro t s hadj
  rw [diagGraph, SimpleGraph.fromRel_adj] at hadj
  obtain ⟨hne, h | h⟩ := hadj
  · exact color8_ne_of_rel t s hne h
  · exact (color8_ne_of_rel s t hne.symm h).symm

theorem not_colorable_seven_m4 : ¬ (diagGraph C8 4).Colorable 7 := by
  rintro ⟨C⟩
  let emb : C8 → Fin 4 → C8 := fun x j => if j = 0 then x else 1
  have hinj : Function.Injective (fun x : C8 => C (emb x)) := by
    intro x y hxy
    by_contra hne
    have hne_emb : emb x ≠ emb y := fun h => hne (by simpa [emb] using congrFun h 0)
    have hadj : (diagGraph C8 4).Adj (emb x) (emb y) := by
      rw [diagGraph, SimpleGraph.fromRel_adj]
      refine ⟨hne_emb, Or.inl (Or.inl ⟨0, ?_⟩)⟩
      intro j hj
      simp [emb, hj]
    exact C.valid hadj hxy
  have hle : Fintype.card C8 ≤ Fintype.card (Fin 7) := Fintype.card_le_of_injective _ hinj
  exact absurd hle (by decide)

/-- Exact chromatic number at `T = C₈`, `m = 4`: attains the clique bound `|C₈| = 8`! -/
theorem chromaticNumber_C8_m4 : (diagGraph C8 4).chromaticNumber = 8 := by
  have h8 : (8 : ℕ∞) = (7 : ℕ) + 1 := rfl
  rw [h8, SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨colorable_eight_m4, not_colorable_seven_m4⟩

/-- Second independent proof of `¬ BoundAlwaysAttained` using `T = C₈`, `m = 4`. -/
theorem bound_not_always_attained_C8 : ¬ BoundAlwaysAttained := by
  intro h
  have h1 := h C8 4 (by decide) (by norm_num) no_complete_mapping_C8
  have h2 : (diagGraph C8 4).chromaticNumber ≤ (8 : ℕ) := colorable_eight_m4.chromaticNumber_le
  rw [h1] at h2
  exact not_colorable_eight_m2 (SimpleGraph.chromaticNumber_le_iff_colorable.mp h2)

end BaileyCameronPraegerSchneider200710726P83

end
