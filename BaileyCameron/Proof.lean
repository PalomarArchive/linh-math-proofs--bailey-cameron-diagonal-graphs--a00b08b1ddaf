module

public import BaileyCameron.Statement

@[expose] public section

/-!
# Disproof of `BoundAlwaysAttained` (`arXiv:2007.10726v2`, Problem 8.3)

Source: R. A. Bailey, Peter J. Cameron, Cheryl E. Praeger, and Csaba Schneider, "The geometry of
diagonal groups", *Transactions of the American Mathematical Society* 375 (2022), 5259–5311
(`doi:10.1090/tran/8507`; preprint `arXiv:2007.10726v2`, Section 8, Problem 8.3).

The bound `χ(Γ_D(T, m)) ≤ χ(Γ_D(T, 2))` of Theorem 7.5(b) (`m` even) is **not** always attained:
for `T = C₄` (which has no complete mapping) and `m = 4`,
`χ(Γ_D(C₄, 4)) ≤ 5 < 6 ≤ χ(Γ_D(C₄, 2))`.

Proof outline (`g` denotes the product of all elements of `C₄`; `g ≠ 1`):
* `prod_C4_ne_one`: `g ≠ 1`.
* `no_complete_mapping_C4`: a complete mapping `φ` would give `g = ∏ x φ(x) = g * g`.
* `not_colorable_five`: in a 5-colouring of `Γ_D(C₄, 2)` some colour class `S` has at least 4 of the
  16 vertices (`16 > 5 * 3`). `S` is independent, so `t ↦ t₀`, `t ↦ t₁`, and `t ↦ t₀⁻¹ t₁` are
  injective on `S`, hence onto `C₄`, and `g = ∏_S t₀⁻¹ t₁ = g⁻¹ * g = 1`, a contradiction.
* `colorable_five`: an explicit 256-entry colour table, packed in base 5 in `tblN`; properness is
  checked by the Lean kernel on the `4 * 1024` single-coordinate changes and the `1024` diagonal
  shifts.
* `bound_not_always_attained`: combine through `chromaticNumber_le_iff_colorable`.
-/

namespace BaileyCameronPraegerSchneider200710726P83

/-! ## The witness group `C₄` and its product invariant -/

/-- The cyclic group of order 4, written multiplicatively. -/
abbrev C4 : Type := Multiplicative (ZMod 4)

/-- The product of all elements of `C₄` is the involution, not the identity. -/
theorem prod_C4_ne_one : (∏ x : C4, x) ≠ 1 := by decide

/-- `C₄` has no complete mapping: `g = ∏ x φ(x) = g * g` would force `g = 1`. -/
theorem no_complete_mapping_C4 : ¬ HasCompleteMapping C4 := by
  rintro ⟨φ, hφ, hψ⟩
  have h1 : ∏ x : C4, (x * φ x) = ∏ x : C4, x :=
    Function.Bijective.prod_comp hψ (fun y => y)
  have h2 : ∏ x : C4, φ x = ∏ x : C4, x :=
    Function.Bijective.prod_comp hφ (fun y => y)
  rw [Finset.prod_mul_distrib, h2] at h1
  exact prod_C4_ne_one (mul_eq_left.mp h1)

/-! ## `Γ_D(C₄, 2)` is not 5-colourable -/

/-- A map into `C₄` that is injective on a set of at least 4 points has full product. -/
theorem prod_eq_of_injOn (S : Finset (Fin 2 → C4)) (hS : 4 ≤ S.card) (f : (Fin 2 → C4) → C4)
    (hf : Set.InjOn f S) : ∏ t ∈ S, f t = ∏ x : C4, x := by
  have hcard : Fintype.card C4 = 4 := by decide
  have himg : S.image f = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hf]
    have h1 : (S.image f).card ≤ Fintype.card C4 := Finset.card_le_univ _
    rw [Finset.card_image_of_injOn hf] at h1
    omega
  rw [← himg, Finset.prod_image hf]

theorem not_colorable_five : ¬ (diagGraph C4 2).Colorable 5 := by
  rintro ⟨C⟩
  have hcard : Fintype.card (Fin 5) * 3 < Fintype.card (Fin 2 → C4) := by decide
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun t => C t) hcard
  set S : Finset (Fin 2 → C4) := Finset.univ.filter (fun t => C t = c) with hSdef
  have hS : 4 ≤ S.card := hc
  -- `S` is an independent set
  have hind : ∀ t ∈ S, ∀ s ∈ S, t ≠ s → ¬ (diagGraph C4 2).Adj t s := by
    intro t ht s hs _ hadj
    have h1 : C t = c := (Finset.mem_filter.mp ht).2
    have h2 : C s = c := (Finset.mem_filter.mp hs).2
    exact C.valid hadj (h1.trans h2.symm)
  have hadj : ∀ t s : Fin 2 → C4, t ≠ s →
      ((∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : C4, ∀ i, s i = x * t i)) →
      (diagGraph C4 2).Adj t s := by
    intro t s hne h
    rw [diagGraph, SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl h⟩
  -- three injective projections
  have inj0 : Set.InjOn (fun t : Fin 2 → C4 => t 0) S := by
    intro t ht s hs h
    by_contra hne
    refine hind t ht s hs hne (hadj t s hne (Or.inl ⟨1, ?_⟩))
    intro j hj
    fin_cases j
    · exact h
    · exact absurd rfl hj
  have inj1 : Set.InjOn (fun t : Fin 2 → C4 => t 1) S := by
    intro t ht s hs h
    by_contra hne
    refine hind t ht s hs hne (hadj t s hne (Or.inl ⟨0, ?_⟩))
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · exact h
  have inj2 : Set.InjOn (fun t : Fin 2 → C4 => (t 0)⁻¹ * t 1) S := by
    intro t ht s hs h
    by_contra hne
    refine hind t ht s hs hne (hadj t s hne (Or.inr ⟨s 0 * (t 0)⁻¹, ?_⟩))
    have h' : (t 0)⁻¹ * t 1 = (s 0)⁻¹ * s 1 := h
    intro i
    fin_cases i
    · simp
    · show s 1 = s 0 * (t 0)⁻¹ * t 1
      rw [mul_assoc, h', mul_inv_cancel_left]
  have p0 := prod_eq_of_injOn S hS _ inj0
  have p1 := prod_eq_of_injOn S hS _ inj1
  have p2 := prod_eq_of_injOn S hS _ inj2
  simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib] at p2
  rw [p0, p1, inv_mul_cancel] at p2
  exact prod_C4_ne_one p2.symm

/-! ## A proper 5-colouring of `Γ_D(C₄, 4)` -/

/-- The colour table, packed in base 5: the colour of `[a, b, c, d]` is the digit of weight
`5 ^ (64 a + 16 b + 4 c + d)`. -/
def tblN : ℕ :=
  27999667615316816264247461632387067000582211886755242205811406463193990779284958403733301648761803138260380551532286462857289333986829917782588852960347374530865035329944487927240

/-- The colour of the vertex `[a, b, c, d]`. -/
def tbl (a b c d : Fin 4) : ℕ :=
  tblN / 5 ^ (64 * a.val + 16 * b.val + 4 * c.val + d.val) % 5

theorem tbl_coord0 : ∀ a a' b c d : Fin 4, a ≠ a' → tbl a b c d ≠ tbl a' b c d := by
  decide +kernel

theorem tbl_coord1 : ∀ a b b' c d : Fin 4, b ≠ b' → tbl a b c d ≠ tbl a b' c d := by
  decide +kernel

theorem tbl_coord2 : ∀ a b c c' d : Fin 4, c ≠ c' → tbl a b c d ≠ tbl a b c' d := by
  decide +kernel

theorem tbl_coord3 : ∀ a b c d d' : Fin 4, d ≠ d' → tbl a b c d ≠ tbl a b c d' := by
  decide +kernel

theorem tbl_diag : ∀ x a b c d : Fin 4, x ≠ 0 →
    tbl a b c d ≠ tbl (x + a) (x + b) (x + c) (x + d) := by
  decide +kernel

/-- Read an element of `C₄ = Multiplicative (ZMod 4)` as an element of `Fin 4`. -/
def val4 (x : C4) : Fin 4 := x

theorem val4_mul (x y : C4) : val4 (x * y) = val4 x + val4 y := rfl

theorem val4_ne {x y : C4} (h : x ≠ y) : val4 x ≠ val4 y := h

theorem val4_ne_zero {x : C4} (h : x ≠ 1) : val4 x ≠ 0 := h

/-- The colouring of `Γ_D(C₄, 4)`. -/
def color (t : Fin 4 → C4) : Fin 5 :=
  ⟨tbl (val4 (t 0)) (val4 (t 1)) (val4 (t 2)) (val4 (t 3)), Nat.mod_lt _ (by norm_num)⟩

theorem color_ne_of_rel (t s : Fin 4 → C4) (hne : t ≠ s)
    (h : (∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : C4, ∀ i, s i = x * t i)) :
    color t ≠ color s := by
  intro hc
  have hc' : tbl (val4 (t 0)) (val4 (t 1)) (val4 (t 2)) (val4 (t 3))
      = tbl (val4 (s 0)) (val4 (s 1)) (val4 (s 2)) (val4 (s 3)) := congrArg Fin.val hc
  rcases h with ⟨i, hi⟩ | ⟨x, hx⟩
  · fin_cases i
    · have h1 : t 1 = s 1 := hi 1 (by decide)
      have h2 : t 2 = s 2 := hi 2 (by decide)
      have h3 : t 3 = s 3 := hi 3 (by decide)
      have h0 : t 0 ≠ s 0 := fun h0 => hne (funext fun j => by fin_cases j <;> assumption)
      rw [h1, h2, h3] at hc'
      exact tbl_coord0 _ _ _ _ _ (val4_ne h0) hc'
    · have h0 : t 0 = s 0 := hi 0 (by decide)
      have h2 : t 2 = s 2 := hi 2 (by decide)
      have h3 : t 3 = s 3 := hi 3 (by decide)
      have h1 : t 1 ≠ s 1 := fun h1 => hne (funext fun j => by fin_cases j <;> assumption)
      rw [h0, h2, h3] at hc'
      exact tbl_coord1 _ _ _ _ _ (val4_ne h1) hc'
    · have h0 : t 0 = s 0 := hi 0 (by decide)
      have h1 : t 1 = s 1 := hi 1 (by decide)
      have h3 : t 3 = s 3 := hi 3 (by decide)
      have h2 : t 2 ≠ s 2 := fun h2 => hne (funext fun j => by fin_cases j <;> assumption)
      rw [h0, h1, h3] at hc'
      exact tbl_coord2 _ _ _ _ _ (val4_ne h2) hc'
    · have h0 : t 0 = s 0 := hi 0 (by decide)
      have h1 : t 1 = s 1 := hi 1 (by decide)
      have h2 : t 2 = s 2 := hi 2 (by decide)
      have h3 : t 3 ≠ s 3 := fun h3 => hne (funext fun j => by fin_cases j <;> assumption)
      rw [h0, h1, h2] at hc'
      exact tbl_coord3 _ _ _ _ _ (val4_ne h3) hc'
  · have hx1 : x ≠ 1 := by
      rintro rfl
      exact hne (funext fun j => by rw [hx j, one_mul])
    rw [hx 0, hx 1, hx 2, hx 3, val4_mul, val4_mul, val4_mul, val4_mul] at hc'
    exact tbl_diag _ _ _ _ _ (val4_ne_zero hx1) hc'

theorem colorable_five : (diagGraph C4 4).Colorable 5 := by
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro t s hadj
  rw [diagGraph, SimpleGraph.fromRel_adj] at hadj
  obtain ⟨hne, h | h⟩ := hadj
  · exact color_ne_of_rel t s hne h
  · exact (color_ne_of_rel s t hne.symm h).symm

/-! ## The bound of Theorem 7.5(b) is not attained at `T = C₄`, `m = 4` -/

/-- Negative resolution of the dichotomy in Problem 8.3: the bound `χ(T, m) ≤ χ(T, 2)` of
Theorem 7.5(b) is not always attained. -/
theorem bound_not_always_attained : ¬ BoundAlwaysAttained := by
  intro h
  have h1 := h C4 4 (by decide) (by norm_num) no_complete_mapping_C4
  have h2 : (diagGraph C4 4).chromaticNumber ≤ (5 : ℕ) := colorable_five.chromaticNumber_le
  rw [h1] at h2
  exact not_colorable_five (SimpleGraph.chromaticNumber_le_iff_colorable.mp h2)

end BaileyCameronPraegerSchneider200710726P83

end
