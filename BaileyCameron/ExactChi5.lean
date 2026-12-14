module

public import BaileyCameron.Statement

@[expose] public section

/-!
# Exact Chromatic Number `χ(Γ_D(C₄, 4)) = 5` (`arXiv:2007.10726v2`, Problem 8.3)

Establishes the exact chromatic number `χ(Γ_D(C₄, 4)) = 5` on `C₄ = Multiplicative (ZMod 4)`:
1. `C₄` has no complete mapping (`not_hasCompleteMapping_c4`: bijection-sum invariant on `ZMod 4`).
2. `Γ_D(C₄, 4)` admits an explicit proper 5-colouring (`c4_four_colorable_five`: depth-4 lookup
   tree over `Fin 4`, checked on the 5 neighbour families).
3. `Γ_D(C₄, 2)` has no proper 5-colouring (`not_c4_two_colorable_five`: pigeonhole `5 · 3 < 16`
   plus Cayley-table transversal sum obstruction on `ZMod 4`).
4. `Γ_D(C₄, 4)` has no proper 4-colouring (`not_c4_four_colorable_four`: verified exact-cover
   refutation certificate across the 5 line directions), hence
   `c4_four_chromaticNumber_eq_five : (diagGraph (Multiplicative (ZMod 4)) 4).chromaticNumber = 5`.
5. Also proves Theorem 7.6 (`stepDownHom`) for arbitrary groups `T` and the all-even-`m ≥ 4`
   corollary `c4_even_ge_four_colorable_five`.
-/

namespace BaileyCameronPraegerSchneider200710726P83

section ProofImpl

private abbrev C4P : Type := Multiplicative (ZMod 4)

private def diagRel (T : Type) [Group T] (m : ℕ) (t s : Fin m → T) : Prop :=
  (∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : T, ∀ i, s i = x * t i)

private lemma sum_eq_of_bijective {α β γ : Type*} [Fintype α] [Fintype β] [AddCommMonoid γ]
    (f : α → β) (hf : Function.Bijective f) (g : β → γ) :
    (∑ x : α, g (f x)) = ∑ y : β, g y := by
  simpa using Equiv.sum_comp (Equiv.ofBijective f hf) g

/-! ### Step 1: `C₄` has no complete mapping -/

private lemma not_hasCompleteMapping_c4 :
    ¬ HasCompleteMapping C4P := by
  rintro ⟨φ, hφ, hψ⟩
  let f : ZMod 4 → ZMod 4 := fun x => Multiplicative.toAdd (φ (Multiplicative.ofAdd x))
  let p : ZMod 4 → ZMod 4 := fun x =>
    Multiplicative.toAdd (Multiplicative.ofAdd x * φ (Multiplicative.ofAdd x))
  have hf : Function.Bijective f :=
    Multiplicative.toAdd.bijective.comp (hφ.comp Multiplicative.ofAdd.bijective)
  have hp : Function.Bijective p :=
    Multiplicative.toAdd.bijective.comp (hψ.comp Multiplicative.ofAdd.bijective)
  have hpf : ∀ x : ZMod 4, p x = x + f x := fun x => by simp [p, f]
  have hs_f : (∑ x : ZMod 4, f x) = ∑ y : ZMod 4, y := sum_eq_of_bijective f hf id
  have hs_p : (∑ x : ZMod 4, p x) = ∑ y : ZMod 4, y := sum_eq_of_bijective p hp id
  have hdouble : (∑ y : ZMod 4, y) + (∑ y : ZMod 4, y) = (∑ y : ZMod 4, y) + 0 := by
    rw [add_zero]
    calc
      (∑ y : ZMod 4, y) + (∑ y : ZMod 4, y) = (∑ x : ZMod 4, x) + (∑ x : ZMod 4, f x) := by
        rw [hs_f]
      _ = ∑ x : ZMod 4, (x + f x) := Finset.sum_add_distrib.symm
      _ = ∑ x : ZMod 4, p x := by simp [hpf]
      _ = ∑ y : ZMod 4, y := hs_p
  have hne_zero : (∑ y : ZMod 4, y) ≠ 0 := by decide
  exact hne_zero (add_left_cancel hdouble)

/-! ### Step 2: Explicit proper 5-colouring of `Γ_D(C₄, 4)` -/

private def pick4 {α : Type} (x0 x1 x2 x3 : α) : Fin 4 → α
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1
  | ⟨2, _⟩ => x2
  | _ => x3

private def fadd : Fin 4 → Fin 4 → Fin 4 :=
  pick4 (pick4 0 1 2 3) (pick4 1 2 3 0) (pick4 2 3 0 1) (pick4 3 0 1 2)

-- 256-entry 5-colouring table (rows `(t₀, t₁)` in lexicographic order, 16 entries `(t₂, t₃)` per row)
private def r00 : Fin 4 → Fin 4 → Fin 5 :=
  pick4 (pick4 0 3 4 2) (pick4 3 1 2 0) (pick4 4 2 0 3) (pick4 2 0 3 1)
private def r01 : Fin 4 → Fin 4 → Fin 5 :=
  pick4 (pick4 3 2 1 4) (pick4 2 0 4 1) (pick4 1 4 3 2) (pick4 4 1 2 0)
private def r02 : Fin 4 → Fin 4 → Fin 5 :=
  pick4 (pick4 4 1 3 0) (pick4 1 3 0 2) (pick4 3 0 4 1) (pick4 0 2 1 3)
private def r03 : Fin 4 → Fin 4 → Fin 5 :=
  pick4 (pick4 2 4 0 1) (pick4 4 2 1 3) (pick4 0 1 2 4) (pick4 1 3 4 2)
private def r10 : Fin 4 → Fin 4 → Fin 5 :=
  pick4 (pick4 3 4 1 0) (pick4 4 3 0 2) (pick4 1 0 3 4) (pick4 0 2 4 3)
private def r11 : Fin 4 → Fin 4 → Fin 5 :=
  pick4 (pick4 4 0 2 1) (pick4 0 2 1 3) (pick4 2 1 4 0) (pick4 1 3 0 2)
private def r12 : Fin 4 → Fin 4 → Fin 5 :=
  pick4 (pick4 2 3 0 4) (pick4 3 1 4 0) (pick4 0 4 2 3) (pick4 4 0 3 1)
private def r13 : Fin 4 → Fin 4 → Fin 5 :=
  pick4 (pick4 1 2 4 3) (pick4 2 0 3 1) (pick4 4 3 1 2) (pick4 3 1 2 0)
private def r20 : Fin 4 → Fin 4 → Fin 5 :=
  pick4 (pick4 1 2 0 4) (pick4 2 0 3 1) (pick4 0 4 1 2) (pick4 3 1 2 0)
private def r21 : Fin 4 → Fin 4 → Fin 5 :=
  pick4 (pick4 0 1 4 3) (pick4 3 4 2 0) (pick4 4 3 0 1) (pick4 2 0 3 4)
private def r22 : Fin 4 → Fin 4 → Fin 5 :=
  pick4 (pick4 3 4 2 1) (pick4 0 2 1 3) (pick4 2 1 3 4) (pick4 1 3 0 2)
private def r23 : Fin 4 → Fin 4 → Fin 5 :=
  pick4 (pick4 4 0 3 2) (pick4 1 3 0 4) (pick4 3 2 4 0) (pick4 0 4 1 3)
private def r30 : Fin 4 → Fin 4 → Fin 5 :=
  pick4 (pick4 4 1 2 3) (pick4 0 2 1 4) (pick4 2 3 4 1) (pick4 1 4 0 2)
private def r31 : Fin 4 → Fin 4 → Fin 5 :=
  pick4 (pick4 2 4 3 0) (pick4 1 3 0 2) (pick4 3 0 2 4) (pick4 0 2 1 3)
private def r32 : Fin 4 → Fin 4 → Fin 5 :=
  pick4 (pick4 1 0 4 2) (pick4 2 4 3 1) (pick4 4 2 1 0) (pick4 3 1 2 4)
private def r33 : Fin 4 → Fin 4 → Fin 5 :=
  pick4 (pick4 0 3 1 4) (pick4 3 1 2 0) (pick4 1 4 0 3) (pick4 2 0 3 1)

private def col4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 5 :=
  pick4 (pick4 r00 r01 r02 r03) (pick4 r10 r11 r12 r13)
        (pick4 r20 r21 r22 r23) (pick4 r30 r31 r32 r33)

private def ztoFin4 (z : ZMod 4) : Fin 4 := ⟨z.val, ZMod.val_lt z⟩
private def toFin4 (x : C4P) : Fin 4 := ztoFin4 (Multiplicative.toAdd x)

private lemma toFin4_inj {x y : C4P} (h : toFin4 x = toFin4 y) : x = y := by
  apply Multiplicative.toAdd.injective
  exact ZMod.val_injective 4 (congrArg Fin.val h)

private lemma ztoFin4_add : ∀ a b : ZMod 4, ztoFin4 (a + b) = fadd (ztoFin4 a) (ztoFin4 b) := by
  decide

private lemma ztoFin4_ne_zero : ∀ a : ZMod 4, a ≠ 0 → ztoFin4 a ≠ 0 := by decide

private lemma col4_ne_0 :
    ∀ a a' b c d : Fin 4, a ≠ a' → col4 a b c d ≠ col4 a' b c d := by decide

private lemma col4_ne_1 :
    ∀ a b b' c d : Fin 4, b ≠ b' → col4 a b c d ≠ col4 a b' c d := by decide

private lemma col4_ne_2 :
    ∀ a b c c' d : Fin 4, c ≠ c' → col4 a b c d ≠ col4 a b c' d := by decide

private lemma col4_ne_3 :
    ∀ a b c d d' : Fin 4, d ≠ d' → col4 a b c d ≠ col4 a b c d' := by decide

private lemma col4_ne_diag :
    ∀ x a b c d : Fin 4, x ≠ 0 →
      col4 a b c d ≠ col4 (fadd x a) (fadd x b) (fadd x c) (fadd x d) := by decide

private lemma witnessColor_ne_of_rel {t s : Fin 4 → C4P}
    (hne : t ≠ s) (hr : diagRel C4P 4 t s) :
    col4 (toFin4 (t 0)) (toFin4 (t 1)) (toFin4 (t 2)) (toFin4 (t 3)) ≠
      col4 (toFin4 (s 0)) (toFin4 (s 1)) (toFin4 (s 2)) (toFin4 (s 3)) := by
  rcases hr with ⟨i, hi⟩ | ⟨x, hx⟩
  · have hti : t i ≠ s i := by
      intro heq
      apply hne
      ext j
      by_cases hj : j = i
      · subst hj; exact heq
      · exact hi j hj
    have hfi : toFin4 (t i) ≠ toFin4 (s i) := fun h => hti (toFin4_inj h)
    fin_cases i
    · rw [hi 1 (by decide), hi 2 (by decide), hi 3 (by decide)]
      exact col4_ne_0 _ _ _ _ _ hfi
    · rw [hi 0 (by decide), hi 2 (by decide), hi 3 (by decide)]
      exact col4_ne_1 _ _ _ _ _ hfi
    · rw [hi 0 (by decide), hi 1 (by decide), hi 3 (by decide)]
      exact col4_ne_2 _ _ _ _ _ hfi
    · rw [hi 0 (by decide), hi 1 (by decide), hi 2 (by decide)]
      exact col4_ne_3 _ _ _ _ _ hfi
  · have hx1 : x ≠ 1 := by
      intro hx1
      apply hne
      ext j
      simp [hx j, hx1]
    have hfx : toFin4 x ≠ 0 :=
      ztoFin4_ne_zero (Multiplicative.toAdd x) (fun h => hx1 (Multiplicative.toAdd.injective h))
    have hm : ∀ j : Fin 4, toFin4 (s j) = fadd (toFin4 x) (toFin4 (t j)) := fun j => by
      rw [hx j]
      exact ztoFin4_add (Multiplicative.toAdd x) (Multiplicative.toAdd (t j))
    rw [hm 0, hm 1, hm 2, hm 3]
    exact col4_ne_diag _ _ _ _ _ hfx

private lemma c4_four_colorable_five :
    (diagGraph C4P 4).Colorable 5 := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun t => col4 (toFin4 (t 0)) (toFin4 (t 1)) (toFin4 (t 2)) (toFin4 (t 3)))
    (fun {t s} hadj => ?_)⟩
  rw [diagGraph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj with ⟨hne, hr | hr⟩
  · exact witnessColor_ne_of_rel hne hr
  · exact (witnessColor_ne_of_rel hne.symm hr).symm

/-! ### Step 3: `Γ_D(C₄, 2)` is not 5-colourable -/

private lemma not_c4_two_colorable_five :
    ¬ (diagGraph C4P 2).Colorable 5 := by
  rintro ⟨C⟩
  have hcard : Fintype.card (Fin 5) * 3 < Fintype.card (Fin 2 → C4P) := by decide
  obtain ⟨c, hc_lt⟩ :=
    Fintype.exists_lt_card_fiber_of_mul_lt_card (fun v : Fin 2 → C4P => C v) hcard
  let S : Finset (Fin 2 → C4P) := Finset.univ.filter (fun v => C v = c)
  have hS4 : 4 ≤ S.card := Nat.succ_le_of_lt hc_lt
  have hnot_adj : ∀ {u w : ↥S}, u ≠ w → ¬ (diagGraph C4P 2).Adj u.1 w.1 := by
    intro u w _ hadj
    have hu : C u.1 = c := (Finset.mem_filter.mp u.2).2
    have hw : C w.1 = c := (Finset.mem_filter.mp w.2).2
    exact C.valid hadj (hu.trans hw.symm)
  let f0 : ↥S → ZMod 4 := fun v => Multiplicative.toAdd (v.1 0)
  let f1 : ↥S → ZMod 4 := fun v => Multiplicative.toAdd (v.1 1)
  let f2 : ↥S → ZMod 4 := fun v => Multiplicative.toAdd ((v.1 0)⁻¹ * v.1 1)
  have hf0_inj : Function.Injective f0 := by
    intro u w heq
    by_contra huw
    have huw1 : u.1 ≠ w.1 := fun h => huw (Subtype.ext h)
    have h0 : u.1 0 = w.1 0 := Multiplicative.toAdd.injective heq
    apply hnot_adj huw
    refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨huw1, Or.inl (Or.inl ⟨1, fun j hj => ?_⟩)⟩
    fin_cases j
    · exact h0
    · exact absurd rfl hj
  have hf1_inj : Function.Injective f1 := by
    intro u w heq
    by_contra huw
    have huw1 : u.1 ≠ w.1 := fun h => huw (Subtype.ext h)
    have h1 : u.1 1 = w.1 1 := Multiplicative.toAdd.injective heq
    apply hnot_adj huw
    refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨huw1, Or.inl (Or.inl ⟨0, fun j hj => ?_⟩)⟩
    fin_cases j
    · exact absurd rfl hj
    · exact h1
  have hf2_inj : Function.Injective f2 := by
    intro u w heq
    by_contra huw
    have huw1 : u.1 ≠ w.1 := fun h => huw (Subtype.ext h)
    have hprod : (u.1 0)⁻¹ * u.1 1 = (w.1 0)⁻¹ * w.1 1 := Multiplicative.toAdd.injective heq
    apply hnot_adj huw
    refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨huw1, Or.inl (Or.inr ⟨w.1 0 * (u.1 0)⁻¹, fun i => ?_⟩)⟩
    fin_cases i
    · show w.1 0 = w.1 0 * (u.1 0)⁻¹ * u.1 0
      rw [mul_assoc, inv_mul_cancel, mul_one]
    · show w.1 1 = w.1 0 * (u.1 0)⁻¹ * u.1 1
      rw [mul_assoc, hprod, mul_inv_cancel_left]
  have hScard_le : Fintype.card ↥S ≤ Fintype.card (ZMod 4) :=
    Fintype.card_le_of_injective f0 hf0_inj
  have hScard_eq : Fintype.card ↥S = Fintype.card (ZMod 4) := by
    have hcoe : Fintype.card ↥S = S.card := Fintype.card_coe S
    have hz : Fintype.card (ZMod 4) = 4 := ZMod.card 4
    omega
  have hf0_bij : Function.Bijective f0 :=
    (Fintype.bijective_iff_injective_and_card f0).mpr ⟨hf0_inj, hScard_eq⟩
  have hf1_bij : Function.Bijective f1 :=
    (Fintype.bijective_iff_injective_and_card f1).mpr ⟨hf1_inj, hScard_eq⟩
  have hf2_bij : Function.Bijective f2 :=
    (Fintype.bijective_iff_injective_and_card f2).mpr ⟨hf2_inj, hScard_eq⟩
  have hs0 : (∑ v : ↥S, f0 v) = ∑ z : ZMod 4, z := sum_eq_of_bijective f0 hf0_bij id
  have hs1 : (∑ v : ↥S, f1 v) = ∑ z : ZMod 4, z := sum_eq_of_bijective f1 hf1_bij id
  have hs2 : (∑ v : ↥S, f2 v) = ∑ z : ZMod 4, z := sum_eq_of_bijective f2 hf2_bij id
  have hf2_eq : ∀ v : ↥S, f2 v = - f0 v + f1 v := fun v => by
    simp [f2, f0, f1]

  have hzero : (∑ z : ZMod 4, z) = 0 := by
    calc
      (∑ z : ZMod 4, z) = ∑ v : ↥S, f2 v := hs2.symm
      _ = ∑ v : ↥S, (- f0 v + f1 v) := by simp [hf2_eq]
      _ = - (∑ v : ↥S, f0 v) + (∑ v : ↥S, f1 v) := by
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
      _ = - (∑ z : ZMod 4, z) + (∑ z : ZMod 4, z) := by rw [hs0, hs1]
      _ = 0 := neg_add_cancel _
  have hne_zero : (∑ z : ZMod 4, z) ≠ 0 := by decide
  exact hne_zero hzero

/-! ### Step 4 (Theorem 7.6 pullback): All even `m ≥ 4` admit a proper 5-colouring -/

private def stepDown {T : Type} [Group T] {m : ℕ} (t : Fin (m + 3) → T) : Fin (m + 1) → T :=
  Fin.cons (t ⟨0, by omega⟩ * (t ⟨1, by omega⟩)⁻¹ * t ⟨2, by omega⟩)
    (fun k : Fin m => t ⟨k.val + 3, by omega⟩)

private lemma stepDown_adj_of_rel {T : Type} [Group T] {m : ℕ} {t s : Fin (m + 3) → T}
    (hne : t ≠ s) (hr : diagRel T (m + 3) t s) :
    (diagGraph T (m + 1)).Adj (stepDown t) (stepDown s) := by
  rw [diagGraph, SimpleGraph.fromRel_adj]
  rcases hr with ⟨⟨iv, hiv⟩, hi⟩ | ⟨x, hx⟩
  · have hti : t ⟨iv, hiv⟩ ≠ s ⟨iv, hiv⟩ := by
      intro heq
      apply hne
      ext j
      by_cases hj : j = ⟨iv, hiv⟩
      · subst hj; exact heq
      · exact hi j hj
    by_cases hi3 : iv < 3
    · have h0ne : stepDown t 0 ≠ stepDown s 0 := by
        change t ⟨0, by omega⟩ * (t ⟨1, by omega⟩)⁻¹ * t ⟨2, by omega⟩ ≠
          s ⟨0, by omega⟩ * (s ⟨1, by omega⟩)⁻¹ * s ⟨2, by omega⟩
        match iv, hiv, hi, hti, hi3 with
        | 0, hiv, hi, hti, _ =>
          have h1 : t ⟨1, by omega⟩ = s ⟨1, by omega⟩ :=
            hi ⟨1, by omega⟩ (by intro h; injection h with h'; cases h')
          have h2 : t ⟨2, by omega⟩ = s ⟨2, by omega⟩ :=
            hi ⟨2, by omega⟩ (by intro h; injection h with h'; cases h')
          intro heq
          rw [h1, h2] at heq
          exact hti (mul_right_cancel (mul_right_cancel heq))
        | 1, hiv, hi, hti, _ =>
          have h0 : t ⟨0, by omega⟩ = s ⟨0, by omega⟩ :=
            hi ⟨0, by omega⟩ (by intro h; injection h with h'; cases h')
          have h2 : t ⟨2, by omega⟩ = s ⟨2, by omega⟩ :=
            hi ⟨2, by omega⟩ (by intro h; injection h with h'; cases h')
          intro heq
          rw [h0, h2] at heq
          exact hti (inv_inj.mp (mul_left_cancel (mul_right_cancel heq)))
        | 2, hiv, hi, hti, _ =>
          have h0 : t ⟨0, by omega⟩ = s ⟨0, by omega⟩ :=
            hi ⟨0, by omega⟩ (by intro h; injection h with h'; cases h')
          have h1 : t ⟨1, by omega⟩ = s ⟨1, by omega⟩ :=
            hi ⟨1, by omega⟩ (by intro h; injection h with h'; cases h')
          intro heq
          rw [h0, h1] at heq
          exact hti (mul_left_cancel heq)
        | iv' + 3, _, _, _, hi3 => omega
      refine ⟨fun heq => h0ne (congrFun heq 0), Or.inl (Or.inl ⟨0, fun j hj => ?_⟩)⟩
      cases j using Fin.cases with
      | zero => exact absurd rfl hj
      | succ k =>
        change t ⟨k.val + 3, _⟩ = s ⟨k.val + 3, _⟩
        exact hi ⟨k.val + 3, by omega⟩ (by intro h; injection h with h'; omega)
    · let k0 : Fin m := ⟨iv - 3, by omega⟩
      have hik : (⟨k0.val + 3, by omega⟩ : Fin (m + 3)) = ⟨iv, hiv⟩ := by
        ext; dsimp [k0]; omega
      have hk_ne : stepDown t (Fin.succ k0) ≠ stepDown s (Fin.succ k0) := by
        change t ⟨k0.val + 3, _⟩ ≠ s ⟨k0.val + 3, _⟩
        simpa [hik] using hti
      refine ⟨fun heq => hk_ne (congrFun heq (Fin.succ k0)),
        Or.inl (Or.inl ⟨Fin.succ k0, fun j hj => ?_⟩)⟩
      cases j using Fin.cases with
      | zero =>
        change t ⟨0, by omega⟩ * (t ⟨1, by omega⟩)⁻¹ * t ⟨2, by omega⟩ =
          s ⟨0, by omega⟩ * (s ⟨1, by omega⟩)⁻¹ * s ⟨2, by omega⟩
        have h0 : t ⟨0, by omega⟩ = s ⟨0, by omega⟩ :=
          hi ⟨0, by omega⟩ (by intro h; injection h with h'; omega)
        have h1 : t ⟨1, by omega⟩ = s ⟨1, by omega⟩ :=
          hi ⟨1, by omega⟩ (by intro h; injection h with h'; omega)
        have h2 : t ⟨2, by omega⟩ = s ⟨2, by omega⟩ :=
          hi ⟨2, by omega⟩ (by intro h; injection h with h'; omega)
        rw [h0, h1, h2]
      | succ k =>
        have hkne : k.val ≠ k0.val := fun h => hj (congrArg Fin.succ (Fin.ext h))
        change t ⟨k.val + 3, _⟩ = s ⟨k.val + 3, _⟩
        exact hi ⟨k.val + 3, by omega⟩ (by
          intro h
          injection h with h'
          dsimp [k0] at hkne
          omega)
  · have hx1 : x ≠ 1 := by
      intro hx1
      apply hne
      ext j
      simp [hx j, hx1]
    have h0mul : stepDown s 0 = x * stepDown t 0 := by
      change s ⟨0, by omega⟩ * (s ⟨1, by omega⟩)⁻¹ * s ⟨2, by omega⟩ =
        x * (t ⟨0, by omega⟩ * (t ⟨1, by omega⟩)⁻¹ * t ⟨2, by omega⟩)
      rw [hx ⟨0, by omega⟩, hx ⟨1, by omega⟩, hx ⟨2, by omega⟩]
      simp [mul_inv_rev, mul_assoc]
    have h0ne : stepDown t 0 ≠ stepDown s 0 := by
      intro heq
      rw [h0mul] at heq
      have heq1 : 1 * stepDown t 0 = x * stepDown t 0 := by
        rw [one_mul]
        exact heq
      exact hx1 (mul_right_cancel heq1).symm
    refine ⟨fun heq => h0ne (congrFun heq 0), Or.inl (Or.inr ⟨x, fun j => ?_⟩)⟩
    cases j using Fin.cases with
    | zero => exact h0mul
    | succ k => exact hx ⟨k.val + 3, by omega⟩

private def stepDownHom (T : Type) [Group T] (m : ℕ) :
    diagGraph T (m + 3) →g diagGraph T (m + 1) where
  toFun := stepDown
  map_rel' {t s} hadj := by
    rw [diagGraph, SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨hne, hr | hr⟩
    · exact stepDown_adj_of_rel hne hr
    · exact (stepDown_adj_of_rel hne.symm hr).symm

theorem c4_even_ge_four_colorable_five (m : ℕ) (heven : Even m) (hm4 : 4 ≤ m) :
    (diagGraph (Multiplicative (ZMod 4)) m).Colorable 5 := by
  rcases heven with ⟨k, rfl⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  induction d with
  | zero => exact c4_four_colorable_five
  | succ d ih =>
    have hprev : (diagGraph (Multiplicative (ZMod 4)) ((d + 2) + (d + 2))).Colorable 5 :=
      ih (by omega)
    have heq1 : (d + 1 + 2) + (d + 1 + 2) = (2 * d + 3) + 3 := by omega
    have heq2 : (d + 2) + (d + 2) = (2 * d + 3) + 1 := by omega
    rw [heq1]
    rw [heq2] at hprev
    exact hprev.of_hom (stepDownHom (Multiplicative (ZMod 4)) (2 * d + 3))


/-! ### Step 5: `Γ_D(C₄, 4)` is not 4-colourable, hence `χ(Γ_D(C₄, 4)) = 5` -/

private inductive T4 (α : Type) where
  | mk : α → α → α → α → T4 α

private def get4 {α : Type} (t : T4 α) : Fin 4 → α
  | ⟨0, _⟩ => match t with | .mk x _ _ _ => x
  | ⟨1, _⟩ => match t with | .mk _ x _ _ => x
  | ⟨2, _⟩ => match t with | .mk _ _ x _ => x
  | _      => match t with | .mk _ _ _ x => x

private def set4 {α : Type} (t : T4 α) : Fin 4 → α → T4 α
  | ⟨0, _⟩, v => match t with | .mk _ b c d => .mk v b c d
  | ⟨1, _⟩, v => match t with | .mk a _ c d => .mk a v c d
  | ⟨2, _⟩, v => match t with | .mk a b _ d => .mk a b v d
  | _,      v => match t with | .mk a b c _ => .mk a b c v

private lemma get4_set4_self {α : Type} (t : T4 α) (i : Fin 4) (v : α) :
    get4 (set4 t i v) i = v := by
  rcases t with ⟨a, b, c, d⟩
  fin_cases i <;> rfl

private lemma get4_set4_of_ne {α : Type} (t : T4 α) {i j : Fin 4} (h : j ≠ i) (v : α) :
    get4 (set4 t i v) j = get4 t j := by
  rcases t with ⟨a, b, c, d⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

private def fill4 {α : Type} (x : α) : T4 α := .mk x x x x

private lemma get4_fill4 {α : Type} (x : α) (i : Fin 4) : get4 (fill4 x) i = x := by
  fin_cases i <;> rfl

private abbrev Pt : Type := Fin 4 × Fin 4 × Fin 4 × Fin 4
private abbrev St : Type := T4 (T4 (T4 (T4 (Option Bool))))

private def getSt (st : St) (p : Pt) : Option Bool :=
  get4 (get4 (get4 (get4 st p.1) p.2.1) p.2.2.1) p.2.2.2

private def setSt (st : St) (p : Pt) (v : Option Bool) : St :=
  let s1 := get4 st p.1
  let s2 := get4 s1 p.2.1
  let s3 := get4 s2 p.2.2.1
  set4 st p.1 (set4 s1 p.2.1 (set4 s2 p.2.2.1 (set4 s3 p.2.2.2 v)))

private lemma getSt_setSt_cases (st : St) (p q : Pt) (v : Option Bool) :
    (q = p ∧ getSt (setSt st p v) q = v) ∨ getSt (setSt st p v) q = getSt st q := by
  rcases p with ⟨p0, p1, p2, p3⟩
  rcases q with ⟨q0, q1, q2, q3⟩
  dsimp only [getSt, setSt]
  by_cases h0 : q0 = p0
  · subst h0
    rw [get4_set4_self]
    by_cases h1 : q1 = p1
    · subst h1
      rw [get4_set4_self]
      by_cases h2 : q2 = p2
      · subst h2
        rw [get4_set4_self]
        by_cases h3 : q3 = p3
        · subst h3
          rw [get4_set4_self]
          exact Or.inl ⟨rfl, rfl⟩
        · rw [get4_set4_of_ne _ h3]
          exact Or.inr rfl
      · rw [get4_set4_of_ne _ h2]
        exact Or.inr rfl
    · rw [get4_set4_of_ne _ h1]
      exact Or.inr rfl
  · rw [get4_set4_of_ne _ h0]
    exact Or.inr rfl

private def soundSt (P : Pt → Bool) (st : St) : Prop :=
  ∀ q : Pt, ∀ b : Bool, getSt st q = some b → P q = b

private def updPt (p : Pt) (b : Bool) (st : St) : Option St :=
  match getSt st p with
  | some b' => if b' == b then some st else none
  | none    => some (setSt st p (some b))

private lemma updPt_of_sound {P : Pt → Bool} {st : St} (hst : soundSt P st)
    {p : Pt} {b : Bool} (hp : P p = b) :
    ∃ st', updPt p b st = some st' ∧ soundSt P st' := by
  dsimp only [updPt]
  cases hget : getSt st p with
  | none =>
    refine ⟨setSt st p (some b), rfl, fun q b' hq => ?_⟩
    rcases getSt_setSt_cases st p q (some b) with ⟨rfl, hself⟩ | hold
    · rw [hself] at hq
      injection hq with hbb
      rw [← hbb]
      exact hp
    · rw [hold] at hq
      exact hst q b' hq
  | some b0 =>
    have hb0 : P p = b0 := hst p b0 hget
    have heq : b0 = b := hb0.symm.trans hp
    subst heq
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨st, rfl, hst⟩

private def upd4 (u0 u1 u2 u3 : Pt) (b0 b1 b2 b3 : Bool) (st : St) : Option St :=
  match updPt u0 b0 st with
  | none => none
  | some st1 =>
    match updPt u1 b1 st1 with
    | none => none
    | some st2 =>
      match updPt u2 b2 st2 with
      | none => none
      | some st3 => updPt u3 b3 st3

private lemma upd4_of_sound {P : Pt → Bool} {st : St} (hst : soundSt P st)
    {u0 u1 u2 u3 : Pt} {b0 b1 b2 b3 : Bool}
    (h0 : P u0 = b0) (h1 : P u1 = b1) (h2 : P u2 = b2) (h3 : P u3 = b3) :
    ∃ st', upd4 u0 u1 u2 u3 b0 b1 b2 b3 st = some st' ∧ soundSt P st' := by
  obtain ⟨st1, e1, hs1⟩ := updPt_of_sound hst h0
  obtain ⟨st2, e2, hs2⟩ := updPt_of_sound hs1 h1
  obtain ⟨st3, e3, hs3⟩ := updPt_of_sound hs2 h2
  obtain ⟨st4, e4, hs4⟩ := updPt_of_sound hs3 h3
  refine ⟨st4, ?_, hs4⟩
  simp [upd4, e1, e2, e3, e4]

private def linePt (dir : Fin 5) (a b c s : Fin 4) : Pt :=
  match dir with
  | ⟨0, _⟩ => (s, a, b, c)
  | ⟨1, _⟩ => (a, s, b, c)
  | ⟨2, _⟩ => (a, b, s, c)
  | ⟨3, _⟩ => (a, b, c, s)
  | _      => (s, fadd s a, fadd s b, fadd s c)

private inductive Cert where
  | contra : Cert
  | line : Fin 5 → Fin 4 → Fin 4 → Fin 4 → Cert → Cert → Cert → Cert → Cert

private def checkCert (st : St) : Cert → Bool
  | .contra => false
  | .line dir a b c c0 c1 c2 c3 =>
    let u0 := linePt dir a b c 0
    let u1 := linePt dir a b c 1
    let u2 := linePt dir a b c 2
    let u3 := linePt dir a b c 3
    (match upd4 u0 u1 u2 u3 true false false false st with
     | none => true | some st' => checkCert st' c0) &&
    (match upd4 u0 u1 u2 u3 false true false false st with
     | none => true | some st' => checkCert st' c1) &&
    (match upd4 u0 u1 u2 u3 false false true false st with
     | none => true | some st' => checkCert st' c2) &&
    (match upd4 u0 u1 u2 u3 false false false true st with
     | none => true | some st' => checkCert st' c3)

private def ExactOne4 (P : Pt → Bool) (u0 u1 u2 u3 : Pt) : Prop :=
  (P u0 = true ∧ P u1 = false ∧ P u2 = false ∧ P u3 = false) ∨
  (P u0 = false ∧ P u1 = true ∧ P u2 = false ∧ P u3 = false) ∨
  (P u0 = false ∧ P u1 = false ∧ P u2 = true ∧ P u3 = false) ∨
  (P u0 = false ∧ P u1 = false ∧ P u2 = false ∧ P u3 = true)

private lemma checkCert_sound {P : Pt → Bool}
    (hLines : ∀ dir a b c,
      ExactOne4 P (linePt dir a b c 0) (linePt dir a b c 1)
                  (linePt dir a b c 2) (linePt dir a b c 3)) :
    ∀ (cert : Cert) (st : St), soundSt P st → checkCert st cert = true → False := by
  intro cert
  induction cert with
  | contra =>
    intro _ _ h
    cases h
  | line dir a b c c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
    intro st hst hchk
    dsimp only [checkCert] at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨h012, hb3⟩
    rcases Bool.and_eq_true_iff.mp h012 with ⟨h01, hb2⟩
    rcases Bool.and_eq_true_iff.mp h01 with ⟨hb0, hb1⟩
    rcases hLines dir a b c with ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩
    · obtain ⟨st', hupd, hst'⟩ := upd4_of_sound hst p0 p1 p2 p3
      rw [hupd] at hb0
      exact ih0 st' hst' hb0
    · obtain ⟨st', hupd, hst'⟩ := upd4_of_sound hst p0 p1 p2 p3
      rw [hupd] at hb1
      exact ih1 st' hst' hb1
    · obtain ⟨st', hupd, hst'⟩ := upd4_of_sound hst p0 p1 p2 p3
      rw [hupd] at hb2
      exact ih2 st' hst' hb2
    · obtain ⟨st', hupd, hst'⟩ := upd4_of_sound hst p0 p1 p2 p3
      rw [hupd] at hb3
      exact ih3 st' hst' hb3

private def fsub : Fin 4 → Fin 4 → Fin 4 :=
  pick4 (pick4 0 3 2 1) (pick4 1 0 3 2) (pick4 2 1 0 3) (pick4 3 2 1 0)

private def ofFin4 (k : Fin 4) : C4P := Multiplicative.ofAdd (k.val : ZMod 4)

private lemma ofFin4_inj : ∀ x y : Fin 4, ofFin4 x = ofFin4 y → x = y := by decide
private lemma ofFin4_fadd : ∀ x y : Fin 4, ofFin4 (fadd x y) = ofFin4 x * ofFin4 y := by decide
private lemma diag_step0 : ∀ s1 s2 : Fin 4, s2 = fadd (fsub s2 s1) s1 := by decide
private lemma diag_step : ∀ s1 s2 z : Fin 4, fadd s2 z = fadd (fsub s2 s1) (fadd s1 z) := by decide

private def ptCoord (p : Pt) : Fin 4 → Fin 4
  | ⟨0, _⟩ => p.1
  | ⟨1, _⟩ => p.2.1
  | ⟨2, _⟩ => p.2.2.1
  | _      => p.2.2.2

private def ptToVert (p : Pt) (j : Fin 4) : C4P := ofFin4 (ptCoord p j)

private lemma linePt_adj (dir : Fin 5) (a b c : Fin 4) {s1 s2 : Fin 4} (hs : s1 ≠ s2) :
    (diagGraph C4P 4).Adj (ptToVert (linePt dir a b c s1)) (ptToVert (linePt dir a b c s2)) := by
  rw [diagGraph, SimpleGraph.fromRel_adj]
  fin_cases dir
  · refine ⟨fun heq => hs (ofFin4_inj _ _ (congrFun heq 0)), Or.inl (Or.inl ⟨0, fun j hj => ?_⟩)⟩
    fin_cases j <;> first | exact absurd rfl hj | rfl
  · refine ⟨fun heq => hs (ofFin4_inj _ _ (congrFun heq 1)), Or.inl (Or.inl ⟨1, fun j hj => ?_⟩)⟩
    fin_cases j <;> first | exact absurd rfl hj | rfl
  · refine ⟨fun heq => hs (ofFin4_inj _ _ (congrFun heq 2)), Or.inl (Or.inl ⟨2, fun j hj => ?_⟩)⟩
    fin_cases j <;> first | exact absurd rfl hj | rfl
  · refine ⟨fun heq => hs (ofFin4_inj _ _ (congrFun heq 3)), Or.inl (Or.inl ⟨3, fun j hj => ?_⟩)⟩
    fin_cases j <;> first | exact absurd rfl hj | rfl
  · refine ⟨fun heq => hs (ofFin4_inj _ _ (congrFun heq 0)),
      Or.inl (Or.inr ⟨ofFin4 (fsub s2 s1), fun j => ?_⟩)⟩
    fin_cases j
    · show ofFin4 s2 = ofFin4 (fsub s2 s1) * ofFin4 s1
      rw [← ofFin4_fadd, ← diag_step0 s1 s2]
    · show ofFin4 (fadd s2 a) = ofFin4 (fsub s2 s1) * ofFin4 (fadd s1 a)
      rw [← ofFin4_fadd, ← diag_step s1 s2 a]
    · show ofFin4 (fadd s2 b) = ofFin4 (fsub s2 s1) * ofFin4 (fadd s1 b)
      rw [← ofFin4_fadd, ← diag_step s1 s2 b]
    · show ofFin4 (fadd s2 c) = ofFin4 (fsub s2 s1) * ofFin4 (fadd s1 c)
      rw [← ofFin4_fadd, ← diag_step s1 s2 c]

private lemma fin4_exact_one :
    ∀ c0 k0 k1 k2 k3 : Fin 4,
      k0 ≠ k1 → k0 ≠ k2 → k0 ≠ k3 → k1 ≠ k2 → k1 ≠ k3 → k2 ≠ k3 →
      ((decide (k0 = c0) = true ∧ decide (k1 = c0) = false ∧ decide (k2 = c0) = false ∧ decide (k3 = c0) = false) ∨
       (decide (k0 = c0) = false ∧ decide (k1 = c0) = true ∧ decide (k2 = c0) = false ∧ decide (k3 = c0) = false) ∨
       (decide (k0 = c0) = false ∧ decide (k1 = c0) = false ∧ decide (k2 = c0) = true ∧ decide (k3 = c0) = false) ∨
       (decide (k0 = c0) = false ∧ decide (k1 = c0) = false ∧ decide (k2 = c0) = false ∧ decide (k3 = c0) = true)) := by
  decide

private def emptySt : St := fill4 (fill4 (fill4 (fill4 none)))
private def initSt : St := setSt emptySt (0, 0, 0, 0) (some true)

-- Exact-cover refutation DAG certificate (76 leaves, 1028 unique nodes):
private def cn3 : Cert := .line 3 2 2 1 .contra .contra (.line 0 2 1 1 .contra .contra .contra (.line 1 3 1 1 .contra .contra (.line 2 3 0 1 .contra .contra .contra .contra) .contra)) .contra
private def cn7 : Cert := .line 3 2 3 2 .contra .contra (.line 0 3 2 1 .contra .contra .contra (.line 1 3 2 1 .contra .contra .contra (.line 2 2 2 2 .contra cn3 .contra .contra))) .contra
private def cn11 : Cert := .line 0 1 3 1 .contra .contra .contra (.line 1 3 3 1 .contra (.line 2 2 1 2 .contra .contra .contra (.line 1 2 2 2 .contra .contra .contra cn7)) .contra .contra)
private def cn15 : Cert := .line 2 1 2 1 .contra .contra .contra (.line 4 0 1 0 .contra (.line 1 2 3 2 .contra (.line 3 2 1 3 .contra .contra cn11 .contra) .contra .contra) .contra .contra)
private def cn19 : Cert := .line 4 1 2 0 .contra (.line 1 1 3 1 .contra .contra (.line 2 1 1 1 .contra .contra (.line 1 1 2 1 .contra cn15 .contra .contra) .contra) .contra) .contra .contra
private def cn23 : Cert := .line 3 0 1 3 (.line 2 0 1 0 .contra .contra .contra (.line 1 0 2 0 .contra .contra .contra (.line 3 0 3 2 cn19 .contra .contra .contra))) .contra .contra .contra
private def cn30 : Cert := .line 2 3 1 1 .contra .contra (.line 1 3 0 1 .contra .contra .contra (.line 4 0 1 2 .contra .contra .contra (.line 3 1 1 2 .contra .contra .contra .contra))) .contra
private def cn34 : Cert := .line 2 2 1 2 .contra .contra (.line 0 1 2 2 .contra .contra (.line 3 2 1 2 .contra .contra (.line 0 1 2 1 .contra .contra .contra cn30) .contra) .contra) .contra
private def cn38 : Cert := .line 3 2 2 3 .contra .contra (.line 0 2 3 1 .contra .contra .contra (.line 2 3 2 1 .contra .contra .contra (.line 1 2 3 2 .contra .contra cn34 .contra))) .contra
private def cn42 : Cert := .line 4 1 2 0 (.line 1 1 3 1 .contra (.line 2 1 1 1 .contra .contra .contra (.line 4 0 1 0 .contra .contra cn38 .contra)) .contra .contra) .contra .contra .contra
private def cn46 : Cert := .line 1 0 3 0 .contra .contra (.line 2 0 1 0 .contra .contra (.line 0 1 2 0 (.line 3 0 1 2 cn42 .contra .contra .contra) .contra .contra .contra) .contra) .contra
private def cn49 : Cert := .line 1 0 1 0 .contra .contra (.line 3 0 2 1 (.line 2 0 2 0 .contra (.line 1 0 3 0 .contra cn23 .contra .contra) .contra .contra) .contra .contra .contra) (.line 2 0 2 0 .contra .contra .contra (.line 3 0 2 3 cn46 .contra .contra .contra))
private def cn53 : Cert := .line 0 0 0 3 .contra .contra .contra (.line 1 3 0 3 (.line 2 3 0 3 (.line 4 1 1 0 .contra .contra .contra cn49) .contra .contra .contra) .contra .contra .contra)
private def cn57 : Cert := .line 1 2 0 2 (.line 2 2 0 2 (.line 4 2 2 0 .contra .contra (.line 3 2 0 0 .contra .contra cn53 .contra) .contra) .contra .contra .contra) .contra .contra .contra
private def cn61 : Cert := .line 4 3 1 2 .contra (.line 0 3 1 2 .contra (.line 2 1 3 2 .contra (.line 3 1 3 2 .contra .contra .contra .contra) .contra .contra) .contra .contra) .contra .contra
private def cn65 : Cert := .line 3 0 0 3 .contra .contra .contra (.line 2 0 0 3 .contra .contra .contra (.line 0 0 2 3 .contra (.line 1 1 2 3 cn61 .contra .contra .contra) .contra .contra))
private def cn69 : Cert := .line 2 3 0 0 .contra .contra .contra (.line 0 0 3 2 .contra (.line 1 3 1 0 .contra .contra .contra (.line 3 3 3 1 cn65 .contra .contra .contra)) .contra .contra)
private def cn73 : Cert := .line 3 2 0 3 .contra (.line 4 3 2 1 .contra (.line 3 1 0 3 .contra .contra (.line 0 0 3 0 .contra .contra .contra cn69) .contra) .contra .contra) .contra .contra
private def cn77 : Cert := .line 0 3 2 0 (.line 3 0 3 2 (.line 4 2 1 3 .contra .contra (.line 0 0 3 1 .contra .contra cn73 .contra) .contra) .contra .contra .contra) .contra .contra .contra
private def cn81 : Cert := .line 3 0 2 1 (.line 4 2 1 0 (.line 2 0 2 0 .contra (.line 1 0 2 0 .contra .contra .contra cn77) .contra .contra) .contra .contra .contra) .contra .contra .contra
private def cn86 : Cert := .line 3 3 1 0 .contra .contra .contra (.line 0 1 0 0 .contra (.line 4 0 3 3 .contra (.line 1 0 3 3 .contra .contra .contra .contra) .contra .contra) .contra .contra)
private def cn90 : Cert := .line 0 2 0 3 (.line 1 0 0 3 .contra .contra (.line 2 0 2 3 (.line 0 1 0 3 .contra .contra .contra cn86) .contra .contra .contra) .contra) .contra .contra .contra
private def cn94 : Cert := .line 0 1 3 2 .contra (.line 2 1 1 2 .contra .contra .contra (.line 1 1 0 2 .contra .contra (.line 3 1 2 0 .contra .contra cn90 .contra) .contra)) .contra .contra
private def cn101 : Cert := .line 3 1 2 1 .contra .contra (.line 0 2 1 0 .contra .contra .contra (.line 3 3 2 1 (.line 4 3 2 0 .contra .contra .contra .contra) .contra .contra .contra)) .contra
private def cn105 : Cert := .line 0 2 0 2 .contra .contra (.line 1 2 0 2 .contra .contra (.line 2 2 2 2 (.line 0 2 1 2 .contra cn101 .contra .contra) .contra .contra .contra) .contra) .contra
private def cn109 : Cert := .line 0 3 1 3 .contra .contra (.line 4 1 3 1 .contra .contra (.line 0 0 2 0 .contra .contra (.line 4 2 0 2 .contra .contra cn105 .contra) .contra) .contra) .contra
private def cn113 : Cert := .line 0 0 2 3 .contra (.line 3 1 0 2 .contra .contra .contra (.line 0 1 1 2 (.line 1 0 1 2 .contra cn109 .contra .contra) .contra .contra .contra)) .contra .contra
private def cn117 : Cert := .line 3 0 3 3 .contra (.line 1 3 1 2 .contra (.line 0 3 1 2 .contra (.line 2 1 3 2 .contra (.line 2 3 1 2 .contra cn94 .contra .contra) .contra .contra) .contra .contra) .contra (.line 3 3 3 1 .contra .contra (.line 4 0 2 3 .contra .contra .contra cn113) .contra)) .contra .contra
private def cn121 : Cert := .line 3 3 2 2 .contra .contra (.line 2 3 2 2 .contra .contra (.line 4 0 0 2 .contra (.line 0 3 3 1 cn117 .contra .contra .contra) .contra .contra) .contra) .contra
private def cn125 : Cert := .line 0 1 1 0 .contra .contra (.line 1 2 1 0 .contra (.line 2 2 1 0 .contra (.line 4 3 3 2 .contra .contra cn121 .contra) .contra .contra) .contra .contra) .contra
private def cn129 : Cert := .line 3 2 3 1 .contra .contra .contra .contra
private def cn132 : Cert := .line 2 1 2 1 .contra .contra .contra (.line 1 1 1 1 .contra .contra .contra (.line 0 3 1 1 .contra cn129 .contra .contra))
private def cn136 : Cert := .line 2 2 1 3 .contra (.line 3 2 1 3 .contra (.line 0 1 3 1 .contra .contra (.line 1 1 3 1 .contra .contra cn132 .contra) .contra) .contra .contra) .contra .contra
private def cn138 : Cert := .line 0 1 1 3 .contra (.line 1 1 1 3 .contra (.line 2 1 1 3 .contra (.line 3 1 1 1 .contra .contra .contra cn125) .contra .contra) .contra .contra) (.line 1 2 1 3 .contra cn136 .contra .contra) .contra
private def cn142 : Cert := .line 2 0 2 0 .contra .contra (.line 0 2 2 0 (.line 4 2 2 0 (.line 1 0 2 0 .contra .contra cn138 .contra) .contra .contra .contra) .contra .contra .contra) .contra
private def cn146 : Cert := .line 1 0 1 0 .contra .contra (.line 0 2 1 0 cn81 .contra .contra .contra) (.line 0 3 1 0 (.line 3 0 3 1 (.line 4 3 1 0 cn142 .contra .contra .contra) .contra .contra .contra) .contra .contra .contra)
private def cn150 : Cert := .line 0 1 3 0 (.line 3 0 1 3 (.line 2 0 1 0 .contra .contra .contra (.line 4 1 3 0 cn146 .contra .contra .contra)) .contra .contra .contra) .contra .contra .contra
private def cn154 : Cert := .line 1 1 1 0 .contra .contra (.line 0 3 1 0 .contra .contra .contra (.line 2 3 3 0 .contra (.line 1 3 0 0 .contra .contra .contra .contra) .contra .contra)) .contra
private def cn158 : Cert := .line 3 3 1 0 .contra (.line 0 1 0 3 .contra (.line 4 0 3 2 .contra (.line 0 2 1 0 .contra cn154 .contra .contra) .contra .contra) .contra .contra) .contra .contra
private def cn162 : Cert := .line 4 0 3 1 .contra .contra (.line 0 1 0 2 (.line 3 0 1 0 .contra .contra (.line 0 1 0 1 .contra .contra .contra cn158) .contra) .contra .contra .contra) .contra
private def cn166 : Cert := .line 2 2 2 2 (.line 1 2 1 2 .contra .contra .contra (.line 3 2 3 1 .contra .contra (.line 1 2 1 3 .contra .contra cn162 .contra) .contra)) .contra .contra .contra
private def cn170 : Cert := .line 2 2 1 1 .contra (.line 1 2 0 1 .contra .contra .contra (.line 3 2 3 0 .contra (.line 1 2 0 2 .contra .contra cn166 .contra) .contra .contra)) .contra .contra
private def cn174 : Cert := .line 0 2 2 0 .contra .contra .contra (.line 2 3 2 0 .contra .contra (.line 4 3 3 1 .contra .contra .contra (.line 3 2 1 1 .contra cn170 .contra .contra)) .contra)
private def cn180 : Cert := .line 0 1 0 2 (.line 2 0 1 2 (.line 1 0 3 2 .contra .contra .contra (.line 4 3 3 2 .contra .contra .contra .contra)) .contra .contra .contra) .contra .contra .contra
private def cn184 : Cert := .line 1 1 1 2 .contra (.line 2 1 1 2 .contra (.line 0 0 1 2 (.line 2 0 0 2 .contra cn180 .contra .contra) .contra .contra .contra) .contra .contra) .contra .contra
private def cn188 : Cert := .line 3 3 2 2 .contra (.line 0 2 2 0 .contra .contra (.line 4 0 0 2 .contra .contra (.line 3 1 1 1 .contra .contra cn184 .contra) .contra) .contra) .contra .contra
private def cn190 : Cert := .line 4 3 2 0 (.line 0 2 2 1 .contra .contra (.line 2 2 2 1 .contra .contra (.line 3 2 2 2 .contra cn174 .contra .contra) .contra) cn188) .contra .contra .contra
private def cn194 : Cert := .line 0 1 1 0 (.line 4 1 1 0 (.line 2 0 1 0 .contra (.line 1 0 2 0 .contra .contra .contra cn190) .contra .contra) .contra .contra .contra) .contra .contra .contra
private def cn198 : Cert := .line 4 1 3 2 .contra (.line 0 1 3 2 .contra (.line 1 1 3 2 .contra (.line 3 1 2 3 .contra .contra .contra .contra) .contra .contra) .contra .contra) .contra .contra
private def cn202 : Cert := .line 3 0 3 0 .contra .contra .contra (.line 1 0 0 3 .contra .contra .contra (.line 0 2 0 3 .contra (.line 2 1 2 3 cn198 .contra .contra .contra) .contra .contra))
private def cn206 : Cert := .line 1 3 0 0 .contra .contra .contra (.line 0 3 0 2 .contra (.line 2 3 1 0 .contra .contra .contra (.line 3 3 1 3 cn202 .contra .contra .contra)) .contra .contra)
private def cn210 : Cert := .line 3 2 3 0 .contra (.line 4 2 3 1 .contra (.line 3 1 3 0 .contra .contra (.line 0 3 0 0 .contra .contra .contra cn206) .contra) .contra .contra) .contra .contra
private def cn214 : Cert := .line 3 0 1 2 (.line 4 1 2 0 (.line 4 1 2 3 .contra .contra (.line 0 3 0 1 .contra .contra cn210 .contra) .contra) .contra .contra .contra) .contra .contra .contra
private def cn221 : Cert := .line 3 0 2 3 (.line 2 0 2 0 .contra .contra .contra (.line 4 2 3 0 (.line 1 0 1 0 .contra cn194 .contra (.line 4 3 1 0 (.line 2 0 1 0 .contra .contra (.line 0 1 2 0 cn214 .contra .contra .contra) .contra) .contra .contra .contra)) .contra .contra .contra)) .contra .contra .contra
private def cn226 : Cert := .line 1 2 0 3 (.line 2 2 0 3 (.line 4 2 2 1 .contra .contra (.line 1 0 3 0 .contra cn150 (.line 0 2 3 0 cn221 .contra .contra .contra) .contra) .contra) .contra .contra .contra) .contra .contra .contra
private def cn230 : Cert := .line 1 3 0 2 (.line 2 3 0 2 (.line 4 1 1 3 .contra .contra .contra (.line 3 2 0 0 .contra .contra .contra cn226)) .contra .contra .contra) .contra .contra .contra
private def cn234 : Cert := .line 2 1 0 1 (.line 4 3 3 0 .contra (.line 3 1 0 0 .contra (.line 0 0 0 2 .contra .contra cn57 cn230) .contra .contra) .contra .contra) .contra .contra .contra
private def cn239 : Cert := .line 2 1 1 0 (.line 0 0 3 3 .contra (.line 3 1 0 3 .contra .contra .contra (.line 1 1 3 0 .contra .contra .contra .contra)) .contra .contra) .contra .contra .contra
private def cn243 : Cert := .line 0 1 0 2 .contra .contra .contra (.line 3 3 1 0 .contra .contra (.line 0 1 0 0 .contra (.line 4 0 3 3 .contra cn239 .contra .contra) .contra .contra) .contra)
private def cn247 : Cert := .line 1 2 3 3 .contra .contra .contra (.line 2 2 3 3 .contra .contra .contra (.line 1 2 0 3 .contra (.line 3 2 1 0 .contra .contra .contra cn243) .contra .contra))
private def cn251 : Cert := .line 0 2 2 0 .contra (.line 2 1 2 0 .contra .contra (.line 3 1 2 2 (.line 4 1 1 1 .contra .contra cn247 .contra) .contra .contra .contra) .contra) .contra .contra
private def cn255 : Cert := .line 3 0 1 1 .contra .contra (.line 4 0 0 1 .contra .contra (.line 2 2 2 3 .contra .contra (.line 3 2 2 2 .contra .contra .contra cn251) .contra) .contra) .contra
private def cn260 : Cert := .line 4 0 3 2 (.line 0 0 3 3 .contra (.line 1 1 3 3 (.line 2 1 1 3 .contra .contra .contra .contra) .contra .contra .contra) .contra .contra) .contra .contra .contra
private def cn264 : Cert := .line 0 3 3 2 .contra .contra .contra (.line 1 3 3 2 .contra .contra .contra (.line 0 0 3 2 (.line 3 0 0 3 .contra .contra cn260 .contra) .contra .contra .contra))
private def cn268 : Cert := .line 1 1 2 2 .contra .contra .contra (.line 4 2 1 1 .contra (.line 2 1 2 2 .contra .contra .contra (.line 1 1 3 2 .contra .contra cn264 .contra)) .contra .contra)
private def cn272 : Cert := .line 4 0 0 1 .contra (.line 0 2 2 3 .contra (.line 1 1 2 3 .contra .contra (.line 3 1 2 2 .contra .contra .contra cn268) .contra) .contra .contra) .contra .contra
private def cn278 : Cert := .line 3 0 3 3 (.line 4 3 3 0 (.line 0 1 1 2 (.line 2 0 1 2 .contra cn255 .contra .contra) (.line 1 1 1 2 .contra (.line 2 1 1 2 .contra (.line 3 1 1 1 .contra .contra cn272 .contra) .contra .contra) .contra .contra) .contra .contra) .contra .contra .contra) .contra .contra .contra
private def cn285 : Cert := .line 0 3 1 3 .contra .contra .contra (.line 3 3 3 1 .contra .contra .contra (.line 0 3 1 0 .contra (.line 3 1 3 1 .contra .contra .contra .contra) .contra .contra))
private def cn289 : Cert := .line 3 0 0 1 .contra .contra (.line 0 0 1 3 .contra (.line 1 1 1 3 (.line 0 3 1 2 .contra cn285 .contra .contra) .contra .contra .contra) .contra .contra) .contra
private def cn293 : Cert := .line 3 2 2 1 .contra .contra .contra (.line 0 2 1 2 .contra .contra .contra (.line 1 3 1 2 .contra .contra (.line 0 0 1 2 cn289 .contra .contra .contra) .contra))
private def cn297 : Cert := .line 2 1 2 3 (.line 4 1 3 2 .contra (.line 0 2 1 3 .contra .contra (.line 1 2 1 3 .contra .contra cn293 .contra) .contra) .contra .contra) .contra .contra .contra
private def cn301 : Cert := .line 0 3 0 3 (.line 2 0 3 3 (.line 1 0 0 3 .contra .contra .contra (.line 0 2 0 3 .contra cn297 .contra .contra)) .contra .contra .contra) .contra .contra .contra
private def cn305 : Cert := .line 4 3 1 2 .contra .contra .contra (.line 1 1 0 1 .contra .contra .contra (.line 3 1 3 0 .contra (.line 4 2 3 0 .contra cn301 .contra .contra) .contra .contra))
private def cn309 : Cert := .line 4 1 0 1 (.line 1 0 0 1 .contra (.line 0 1 0 1 (.line 0 2 0 1 .contra .contra .contra cn305) .contra .contra .contra) .contra .contra) .contra .contra .contra
private def cn313 : Cert := .line 4 3 2 1 .contra .contra (.line 0 1 0 3 .contra .contra (.line 1 2 0 3 .contra (.line 3 0 1 0 .contra cn309 .contra .contra) .contra .contra) .contra) .contra
private def cn317 : Cert := .line 2 0 1 0 .contra .contra .contra (.line 4 1 3 0 (.line 4 2 1 3 .contra .contra .contra (.line 0 1 0 2 .contra .contra .contra cn313)) .contra .contra .contra)
private def cn321 : Cert := .line 1 0 2 0 .contra (.line 2 0 1 0 .contra .contra (.line 1 0 3 0 .contra .contra .contra (.line 0 3 3 0 cn278 .contra .contra .contra)) .contra) .contra (.line 0 3 2 0 (.line 3 0 3 2 (.line 4 3 2 0 cn317 .contra .contra .contra) .contra .contra .contra) .contra .contra .contra)
private def cn325 : Cert := .line 0 2 1 0 (.line 3 0 2 1 (.line 2 0 2 0 .contra (.line 4 2 1 0 cn321 .contra .contra .contra) .contra .contra) .contra .contra .contra) .contra .contra .contra
private def cn329 : Cert := .line 3 1 1 3 (.line 0 1 3 2 .contra .contra .contra (.line 2 3 1 2 .contra .contra .contra (.line 3 3 1 2 .contra .contra .contra .contra))) .contra .contra .contra
private def cn333 : Cert := .line 4 1 3 2 .contra .contra .contra (.line 2 1 0 1 .contra .contra .contra (.line 3 1 0 3 .contra (.line 1 1 3 0 .contra cn329 .contra .contra) .contra .contra))
private def cn337 : Cert := .line 2 0 0 1 .contra (.line 0 0 1 1 (.line 0 0 2 1 .contra .contra .contra (.line 1 3 2 1 cn333 .contra .contra .contra)) .contra .contra .contra) .contra .contra
private def cn341 : Cert := .line 0 0 1 2 .contra .contra .contra (.line 4 2 3 1 .contra .contra (.line 0 0 1 3 .contra .contra (.line 3 0 0 1 .contra cn337 .contra .contra) .contra) .contra)
private def cn345 : Cert := .line 0 2 3 0 (.line 3 0 2 3 (.line 4 2 3 0 (.line 4 1 2 3 .contra .contra .contra cn341) .contra .contra .contra) .contra .contra .contra) .contra .contra .contra
private def cn349 : Cert := .line 0 1 2 0 (.line 3 0 1 2 (.line 2 0 1 0 .contra .contra (.line 1 0 3 0 .contra .contra cn345 .contra) .contra) .contra .contra .contra) .contra .contra .contra
private def cn353 : Cert := .line 2 0 0 1 .contra .contra .contra (.line 0 0 2 1 .contra .contra .contra (.line 3 3 0 2 .contra (.line 1 3 2 2 .contra .contra .contra .contra) .contra .contra))
private def cn357 : Cert := .line 4 3 1 3 .contra .contra .contra (.line 0 1 3 1 .contra (.line 1 1 3 1 .contra (.line 0 0 3 1 cn353 .contra .contra .contra) .contra .contra) .contra .contra)
private def cn361 : Cert := .line 2 1 1 2 .contra (.line 0 1 3 2 .contra .contra .contra (.line 2 3 1 2 .contra .contra .contra (.line 1 3 0 2 .contra .contra cn357 .contra))) .contra .contra
private def cn367 : Cert := .line 4 3 2 3 .contra .contra .contra (.line 0 0 3 0 .contra .contra .contra (.line 2 3 0 0 .contra .contra .contra (.line 3 3 0 1 .contra .contra .contra .contra)))
private def cn371 : Cert := .line 0 2 0 2 (.line 2 0 2 2 (.line 0 2 1 2 .contra .contra .contra (.line 1 3 1 2 .contra .contra cn367 .contra)) .contra .contra .contra) .contra .contra .contra
private def cn375 : Cert := .line 0 3 1 1 .contra .contra (.line 4 1 3 3 .contra .contra (.line 0 2 0 0 .contra .contra (.line 3 2 2 0 cn371 .contra .contra .contra) .contra) .contra) .contra
private def cn379 : Cert := .line 0 1 1 1 .contra .contra .contra (.line 1 3 1 1 .contra (.line 0 2 0 1 .contra .contra .contra (.line 3 3 2 0 .contra cn375 .contra .contra)) .contra .contra)
private def cn383 : Cert := .line 4 2 0 1 .contra (.line 0 1 1 2 .contra .contra (.line 1 2 1 2 .contra (.line 3 2 1 1 .contra .contra cn379 .contra) .contra .contra) .contra) .contra .contra
private def cn387 : Cert := .line 2 1 2 2 .contra .contra (.line 0 2 2 2 .contra (.line 1 1 1 2 .contra (.line 0 3 1 2 .contra .contra .contra (.line 2 3 3 2 .contra cn361 .contra .contra)) .contra (.line 3 1 3 1 .contra .contra cn383 .contra)) .contra .contra) .contra
private def cn391 : Cert := .line 0 3 3 0 .contra .contra (.line 1 2 3 0 .contra .contra .contra (.line 3 2 3 3 (.line 4 1 1 1 .contra cn387 .contra .contra) .contra .contra .contra)) .contra
private def cn395 : Cert := .line 3 0 1 1 .contra .contra .contra (.line 4 0 0 2 .contra .contra .contra (.line 1 3 3 1 .contra .contra .contra (.line 3 3 3 3 .contra cn391 .contra .contra)))
private def cn399 : Cert := .line 2 1 1 1 (.line 0 1 3 1 .contra .contra .contra (.line 1 3 3 1 .contra (.line 3 3 0 3 .contra .contra .contra .contra) .contra .contra)) .contra .contra .contra
private def cn403 : Cert := .line 2 1 0 0 .contra (.line 0 0 3 0 .contra .contra (.line 4 2 1 2 .contra .contra (.line 0 1 0 1 .contra cn399 .contra .contra) .contra) .contra) .contra .contra
private def cn407 : Cert := .line 0 1 0 3 (.line 3 0 1 0 .contra .contra .contra (.line 4 1 0 3 (.line 1 1 1 0 cn403 .contra .contra .contra) .contra .contra .contra)) .contra .contra .contra
private def cn411 : Cert := .line 0 3 3 0 .contra .contra .contra (.line 1 3 3 0 .contra .contra .contra (.line 3 2 1 3 .contra .contra .contra (.line 2 2 1 3 .contra .contra .contra cn407)))
private def cn415 : Cert := .line 4 0 0 2 .contra (.line 0 3 3 1 .contra .contra (.line 1 2 3 1 .contra .contra .contra (.line 3 2 3 3 .contra cn411 .contra .contra)) .contra) .contra .contra
private def cn421 : Cert := .line 0 1 3 0 (.line 3 0 1 3 (.line 4 1 3 0 (.line 0 1 1 3 cn395 (.line 2 1 1 3 .contra (.line 3 1 1 1 .contra .contra .contra cn415) .contra .contra) .contra .contra) .contra .contra .contra) .contra .contra .contra) .contra .contra .contra
private def cn425 : Cert := .line 1 0 2 0 .contra cn349 (.line 0 2 2 0 (.line 4 2 2 0 (.line 2 0 1 0 .contra .contra .contra cn421) .contra .contra .contra) .contra .contra .contra) .contra
private def cn429 : Cert := .line 0 3 1 0 (.line 3 0 3 1 (.line 2 0 3 0 .contra (.line 4 3 1 0 cn425 .contra .contra .contra) .contra .contra) .contra .contra .contra) .contra .contra .contra
private def cn433 : Cert := .line 1 3 0 3 (.line 2 3 0 3 (.line 4 1 1 0 .contra .contra .contra (.line 1 0 1 0 .contra .contra cn325 cn429)) .contra .contra .contra) .contra .contra .contra
private def cn437 : Cert := .line 2 1 0 2 (.line 4 3 3 1 .contra (.line 3 1 0 0 .contra .contra (.line 0 0 0 3 .contra .contra .contra cn433) .contra) .contra .contra) .contra .contra .contra
private def cn442 : Cert := .line 1 0 2 3 .contra .contra .contra (.line 1 1 0 0 .contra .contra (.line 2 1 2 0 (.line 4 1 2 3 .contra .contra .contra .contra) .contra .contra .contra) .contra)
private def cn446 : Cert := .line 4 3 2 2 .contra .contra (.line 0 3 2 2 .contra .contra .contra (.line 3 3 3 2 .contra .contra (.line 0 3 2 3 cn442 .contra .contra .contra) .contra)) .contra
private def cn450 : Cert := .line 3 2 1 1 .contra .contra .contra (.line 2 2 1 3 .contra (.line 3 2 1 0 (.line 0 1 0 0 .contra .contra cn446 .contra) .contra .contra .contra) .contra .contra)
private def cn454 : Cert := .line 0 0 3 3 .contra .contra .contra (.line 4 1 0 0 .contra .contra .contra (.line 1 2 2 2 .contra (.line 2 2 1 2 .contra .contra cn450 .contra) .contra .contra))
private def cn461 : Cert := .line 1 3 3 1 .contra .contra .contra (.line 0 2 3 1 (.line 2 0 2 1 .contra .contra .contra (.line 3 0 2 2 .contra .contra .contra .contra)) .contra .contra .contra)
private def cn465 : Cert := .line 1 0 2 0 .contra (.line 0 2 2 0 .contra .contra .contra (.line 4 3 3 1 .contra .contra .contra (.line 0 3 3 1 .contra .contra .contra cn461))) .contra .contra
private def cn469 : Cert := .line 0 1 1 1 (.line 3 0 1 1 .contra (.line 2 0 1 0 .contra .contra (.line 4 1 2 0 cn465 .contra .contra .contra) .contra) .contra .contra) .contra .contra .contra
private def cn473 : Cert := .line 4 2 0 2 .contra .contra (.line 2 1 3 3 .contra .contra .contra (.line 3 1 3 3 .contra .contra .contra (.line 4 2 2 2 .contra cn469 .contra .contra))) .contra
private def cn477 : Cert := .line 4 1 3 0 .contra .contra .contra (.line 3 3 0 2 .contra .contra .contra (.line 0 0 2 0 .contra .contra (.line 1 2 2 0 cn473 .contra .contra .contra) .contra))
private def cn481 : Cert := .line 1 1 2 0 .contra .contra .contra (.line 3 1 3 2 (.line 2 1 3 0 .contra .contra (.line 0 0 2 3 .contra .contra (.line 1 2 2 3 (.line 3 2 0 2 .contra .contra .contra (.line 2 2 0 3 .contra .contra cn454 .contra)) .contra .contra .contra) cn477) .contra) .contra .contra .contra)
private def cn487 : Cert := .line 3 3 2 0 (.line 0 2 0 1 (.line 4 2 0 1 (.line 2 3 1 0 .contra .contra .contra .contra) .contra .contra .contra) .contra .contra .contra) .contra .contra .contra
private def cn491 : Cert := .line 4 3 2 3 .contra .contra .contra (.line 1 1 3 0 .contra .contra (.line 2 1 2 0 .contra .contra .contra (.line 0 2 0 0 .contra .contra .contra cn487)) .contra)
private def cn495 : Cert := .line 3 0 3 1 .contra .contra (.line 1 0 1 0 .contra (.line 0 1 1 0 (.line 1 3 1 2 .contra .contra cn491 .contra) .contra .contra .contra) .contra .contra) .contra
private def cn499 : Cert := .line 0 1 0 2 (.line 1 0 0 2 .contra (.line 2 0 3 2 .contra (.line 0 3 1 2 cn495 .contra .contra .contra) .contra .contra) .contra .contra) .contra .contra .contra
private def cn503 : Cert := .line 3 2 1 0 (.line 4 3 2 2 .contra .contra (.line 0 1 0 0 .contra .contra (.line 3 1 1 0 .contra cn499 .contra .contra) .contra) .contra) .contra .contra .contra
private def cn507 : Cert := .line 2 1 1 1 (.line 1 1 0 1 .contra (.line 2 2 1 0 (.line 1 2 0 0 .contra cn503 .contra .contra) .contra .contra .contra) .contra .contra) .contra .contra .contra
private def cn511 : Cert := .line 4 0 1 3 .contra (.line 0 1 2 0 .contra (.line 2 1 1 0 .contra .contra (.line 3 1 1 2 cn507 .contra .contra .contra) .contra) .contra .contra) .contra .contra
private def cn515 : Cert := .line 2 2 1 1 .contra .contra .contra (.line 4 3 1 3 .contra .contra (.line 1 0 1 3 (.line 2 0 0 3 .contra (.line 4 0 1 3 cn481 .contra .contra .contra) .contra .contra) .contra (.line 3 0 2 1 .contra .contra .contra cn511) .contra) .contra)
private def cn521 : Cert := .line 2 3 2 3 .contra .contra (.line 0 2 0 3 .contra .contra (.line 1 2 0 3 .contra .contra (.line 3 2 3 0 .contra .contra .contra .contra) .contra) .contra) .contra
private def cn525 : Cert := .line 4 0 2 3 .contra (.line 0 0 2 3 .contra .contra (.line 1 2 2 3 (.line 0 2 2 3 .contra .contra .contra cn521) .contra .contra .contra) .contra) .contra .contra
private def cn529 : Cert := .line 0 3 3 0 .contra .contra (.line 2 2 3 0 .contra .contra .contra (.line 4 1 1 2 .contra .contra (.line 1 1 3 0 .contra cn525 .contra .contra) .contra)) .contra
private def cn533 : Cert := .line 1 3 3 0 (.line 3 0 2 3 (.line 1 0 3 0 .contra .contra (.line 0 2 3 0 cn529 .contra .contra .contra) .contra) .contra .contra .contra) .contra .contra .contra
private def cn537 : Cert := .line 2 3 0 3 .contra (.line 4 1 2 0 .contra .contra .contra (.line 2 2 0 0 .contra (.line 0 0 3 0 .contra .contra .contra cn533) .contra .contra)) .contra .contra
private def cn543 : Cert := .line 3 0 1 1 (.line 1 0 1 1 .contra .contra .contra (.line 0 3 1 1 cn129 .contra .contra .contra)) .contra .contra .contra
private def cn547 : Cert := .line 1 2 1 0 .contra .contra (.line 1 2 3 2 .contra (.line 4 3 1 0 .contra .contra (.line 1 0 1 0 .contra cn543 .contra .contra) .contra) .contra .contra) .contra
private def cn551 : Cert := .line 1 0 0 3 .contra .contra .contra (.line 3 0 3 0 .contra .contra .contra (.line 0 3 0 2 .contra .contra (.line 2 2 3 2 cn547 .contra .contra .contra) .contra))
private def cn555 : Cert := .line 3 2 1 2 (.line 1 2 2 1 .contra .contra .contra (.line 4 1 0 3 .contra .contra (.line 0 2 1 0 .contra .contra cn551 .contra) .contra)) .contra .contra .contra
private def cn559 : Cert := .line 0 0 1 1 .contra (.line 0 2 1 1 .contra .contra .contra (.line 4 3 2 2 .contra .contra .contra (.line 2 2 1 0 .contra .contra cn555 .contra))) .contra .contra
private def cn563 : Cert := .line 3 3 3 1 .contra (.line 0 3 1 3 .contra (.line 3 1 3 1 .contra .contra .contra (.line 2 1 3 0 .contra .contra .contra .contra)) .contra .contra) .contra .contra
private def cn567 : Cert := .line 0 2 0 0 .contra (.line 1 1 0 0 .contra .contra (.line 4 1 3 3 .contra (.line 0 3 1 1 .contra .contra .contra cn563) .contra .contra) .contra) .contra .contra
private def cn571 : Cert := .line 0 2 2 1 (.line 3 0 2 2 .contra (.line 0 2 2 0 .contra .contra .contra (.line 2 3 2 0 .contra .contra cn567 .contra)) .contra .contra) .contra .contra .contra
private def cn575 : Cert := .line 0 0 1 1 (.line 1 0 1 1 (.line 0 2 1 0 .contra .contra (.line 2 2 2 0 .contra cn571 .contra .contra) .contra) .contra .contra .contra) .contra .contra .contra
private def cn581 : Cert := .line 3 2 0 2 .contra .contra (.line 4 2 0 0 .contra .contra (.line 2 2 0 2 .contra .contra (.line 1 1 1 1 cn559 .contra (.line 2 1 2 1 .contra (.line 3 1 2 1 .contra cn575 .contra .contra) .contra .contra) .contra) .contra) .contra) .contra
private def cn585 : Cert := .line 2 2 0 3 .contra (.line 4 2 3 1 .contra .contra (.line 2 2 0 0 .contra .contra .contra (.line 1 2 3 0 cn581 .contra .contra .contra)) .contra) .contra .contra
private def cn589 : Cert := .line 1 3 1 0 (.line 3 3 0 1 (.line 0 0 1 3 .contra .contra (.line 1 2 1 3 cn585 .contra .contra .contra) .contra) .contra .contra .contra) .contra .contra .contra
private def cn593 : Cert := .line 1 1 2 0 (.line 0 0 2 0 .contra (.line 2 1 0 0 .contra .contra (.line 0 0 1 0 .contra .contra (.line 3 2 0 1 (.line 4 2 3 2 .contra .contra (.line 0 0 1 3 .contra .contra .contra cn537) .contra) .contra .contra .contra) cn589) .contra) .contra .contra) .contra .contra .contra
private def cn600 : Cert := .line 3 0 2 1 .contra (.line 0 2 2 1 .contra (.line 4 1 1 0 .contra (.line 1 0 1 0 .contra .contra .contra .contra) .contra .contra) .contra .contra) .contra .contra
private def cn604 : Cert := .line 1 3 1 2 .contra .contra (.line 3 3 2 1 .contra .contra (.line 0 2 1 1 (.line 2 0 2 1 .contra cn600 .contra .contra) .contra .contra .contra) .contra) .contra
private def cn608 : Cert := .line 2 1 1 3 .contra .contra (.line 0 1 2 3 .contra (.line 1 0 2 3 (.line 4 0 2 3 cn604 .contra .contra .contra) .contra .contra .contra) .contra .contra) .contra
private def cn612 : Cert := .line 0 3 3 1 .contra .contra .contra (.line 4 0 0 2 .contra .contra .contra (.line 1 1 1 3 .contra .contra (.line 3 1 2 1 .contra .contra .contra cn608) .contra))
private def cn616 : Cert := .line 2 1 3 3 .contra .contra .contra (.line 1 1 3 3 .contra .contra .contra (.line 3 1 3 3 .contra .contra .contra (.line 3 0 3 3 cn612 .contra .contra .contra)))
private def cn620 : Cert := .line 4 2 1 3 .contra (.line 0 3 2 0 .contra (.line 3 1 3 2 (.line 2 0 3 0 .contra .contra .contra cn616) .contra .contra .contra) .contra .contra) .contra .contra
private def cn624 : Cert := .line 1 0 1 3 .contra .contra (.line 3 0 2 1 .contra .contra .contra (.line 2 0 2 3 .contra (.line 4 2 1 3 cn593 .contra .contra .contra) .contra .contra)) (.line 0 3 1 3 (.line 2 0 3 3 .contra (.line 3 0 3 1 .contra .contra .contra cn620) .contra .contra) .contra .contra .contra)
private def cn628 : Cert := .line 0 2 3 1 .contra .contra (.line 3 2 2 3 .contra (.line 2 2 2 1 .contra .contra .contra (.line 4 0 1 3 .contra .contra cn624 .contra)) .contra .contra) .contra
private def cn632 : Cert := .line 1 1 0 3 (.line 2 1 0 3 (.line 4 3 3 2 .contra (.line 1 2 3 1 .contra (.line 0 1 3 1 .contra .contra (.line 3 2 1 3 .contra cn515 .contra .contra) .contra) cn628 .contra) .contra .contra) .contra .contra .contra) .contra .contra .contra
private def cn636 : Cert := .line 1 3 0 2 (.line 2 3 0 2 (.line 4 1 1 3 .contra .contra .contra (.line 3 1 0 0 .contra .contra .contra cn632)) .contra .contra .contra) .contra .contra .contra
private def cn639 : Cert := .line 4 2 2 3 .contra .contra (.line 3 2 0 0 .contra (.line 0 0 0 2 .contra (.line 1 1 0 2 cn437 .contra .contra .contra) .contra cn636) .contra .contra) .contra
private def cn645 : Cert := .line 0 2 3 0 .contra (.line 2 1 2 0 .contra .contra .contra (.line 0 2 0 0 .contra .contra .contra (.line 3 3 2 0 .contra .contra .contra .contra))) .contra .contra
private def cn649 : Cert := .line 1 0 0 1 .contra .contra .contra (.line 4 3 0 1 (.line 0 1 2 3 .contra (.line 4 0 1 2 .contra cn645 .contra .contra) .contra .contra) .contra .contra .contra)
private def cn653 : Cert := .line 2 0 2 1 .contra .contra .contra (.line 0 2 0 1 .contra .contra (.line 3 2 2 0 .contra (.line 0 2 0 2 .contra .contra .contra cn649) .contra .contra) .contra)
private def cn657 : Cert := .line 1 2 1 3 .contra .contra (.line 4 0 3 1 .contra .contra (.line 1 0 3 1 .contra .contra (.line 3 0 2 3 .contra cn653 .contra .contra) .contra) .contra) .contra
private def cn661 : Cert := .line 2 3 1 3 (.line 1 3 0 3 .contra (.line 2 3 3 3 .contra (.line 0 3 1 3 .contra .contra .contra cn657) .contra .contra) .contra .contra) .contra .contra .contra
private def cn665 : Cert := .line 3 1 1 0 .contra (.line 4 0 3 0 .contra (.line 3 0 1 0 .contra .contra (.line 0 1 0 3 .contra .contra .contra cn661) .contra) .contra .contra) .contra .contra
private def cn669 : Cert := .line 2 0 1 2 (.line 1 0 0 2 .contra (.line 2 1 1 1 (.line 1 1 0 1 .contra cn665 .contra .contra) .contra .contra .contra) .contra .contra) .contra .contra .contra
private def cn676 : Cert := .line 1 3 3 1 .contra .contra .contra (.line 1 0 0 1 .contra .contra (.line 4 2 0 1 (.line 3 3 1 3 .contra .contra .contra .contra) .contra .contra .contra) .contra)
private def cn680 : Cert := .line 4 0 3 1 .contra .contra .contra (.line 0 0 3 1 .contra (.line 1 1 3 1 (.line 0 3 3 1 .contra .contra .contra cn676) .contra .contra .contra) .contra .contra)
private def cn684 : Cert := .line 2 2 3 1 (.line 0 3 2 3 .contra .contra (.line 3 2 3 2 .contra .contra .contra (.line 0 3 2 0 .contra .contra .contra cn680)) .contra) .contra .contra .contra
private def cn688 : Cert := .line 0 1 0 1 .contra (.line 1 1 0 1 .contra (.line 4 0 3 0 .contra (.line 0 3 0 1 .contra .contra cn684 .contra) .contra .contra) .contra .contra) .contra .contra
private def cn692 : Cert := .line 0 1 3 3 .contra .contra (.line 3 1 1 1 (.line 2 1 1 0 .contra (.line 3 1 1 0 .contra cn688 .contra .contra) .contra .contra) .contra .contra .contra) .contra
private def cn696 : Cert := .line 1 1 2 3 .contra (.line 0 1 2 3 .contra (.line 2 1 1 3 .contra .contra (.line 2 2 1 3 .contra .contra .contra cn692) .contra) .contra .contra) .contra .contra
private def cn700 : Cert := .line 2 2 0 1 .contra .contra (.line 2 1 0 0 .contra .contra (.line 0 0 3 0 .contra .contra (.line 4 2 1 2 .contra .contra cn696 .contra) .contra) .contra) .contra
private def cn707 : Cert := .line 3 2 1 3 (.line 0 1 0 0 .contra .contra .contra (.line 1 3 0 0 .contra (.line 4 3 1 1 .contra .contra .contra .contra) .contra .contra)) .contra .contra .contra
private def cn711 : Cert := .line 1 0 0 1 .contra .contra (.line 4 2 0 1 (.line 0 1 3 0 .contra .contra (.line 2 2 1 0 .contra .contra .contra cn707) .contra) .contra .contra .contra) .contra
private def cn715 : Cert := .line 1 0 3 0 .contra .contra .contra (.line 2 1 1 1 (.line 0 1 0 1 .contra (.line 3 1 1 0 .contra cn711 .contra .contra) .contra .contra) .contra .contra .contra)
private def cn719 : Cert := .line 0 0 2 1 .contra (.line 1 1 2 1 (.line 4 3 1 0 .contra (.line 2 0 3 0 .contra .contra .contra cn715) .contra .contra) .contra .contra .contra) .contra .contra
private def cn721 : Cert := .line 0 0 2 0 .contra (.line 1 1 2 0 (.line 3 1 0 2 (.line 0 0 2 1 .contra .contra cn700 .contra) .contra .contra .contra) .contra .contra .contra) (.line 3 2 0 2 cn719 .contra .contra .contra) .contra
private def cn725 : Cert := .line 3 0 3 2 .contra (.line 2 0 3 1 .contra .contra (.line 4 1 2 1 .contra .contra .contra (.line 2 3 0 0 .contra cn721 .contra .contra)) .contra) .contra .contra
private def cn729 : Cert := .line 3 1 1 3 .contra .contra (.line 2 1 1 2 .contra .contra .contra (.line 4 0 2 1 .contra (.line 1 0 2 1 .contra (.line 0 1 2 1 (.line 2 0 1 1 .contra .contra (.line 3 0 1 2 .contra cn669 .contra .contra) .contra) .contra .contra .contra) .contra cn725) .contra .contra)) .contra
private def cn734 : Cert := .line 2 2 2 1 .contra (.line 0 2 0 1 .contra (.line 3 1 2 0 .contra (.line 2 1 2 0 .contra .contra .contra .contra) .contra .contra) .contra .contra) .contra .contra
private def cn738 : Cert := .line 1 1 2 0 (.line 1 0 3 1 .contra .contra (.line 2 0 2 1 .contra .contra .contra (.line 0 2 1 1 .contra .contra cn734 .contra)) .contra) .contra .contra .contra
private def cn742 : Cert := .line 0 2 1 3 .contra (.line 1 2 1 3 .contra .contra .contra (.line 4 1 3 1 .contra .contra (.line 0 0 2 0 .contra cn738 .contra .contra) .contra)) .contra .contra
private def cn746 : Cert := .line 3 1 0 1 .contra (.line 0 0 1 0 .contra .contra (.line 2 2 0 0 .contra (.line 3 1 2 1 .contra .contra .contra cn742) .contra .contra) .contra) .contra .contra
private def cn751 : Cert := .line 3 0 3 1 .contra (.line 1 0 1 0 .contra (.line 0 1 1 0 (.line 3 2 1 1 .contra .contra .contra .contra) .contra .contra .contra) .contra .contra) .contra .contra
private def cn755 : Cert := .line 2 1 3 3 (.line 1 1 3 3 .contra (.line 4 0 2 2 .contra (.line 0 3 1 1 cn751 .contra .contra .contra) .contra .contra) .contra .contra) .contra .contra .contra
private def cn759 : Cert := .line 1 1 1 1 .contra .contra (.line 1 3 0 0 .contra .contra .contra (.line 3 3 3 0 (.line 0 3 0 3 .contra cn755 .contra .contra) .contra .contra .contra)) .contra
private def cn763 : Cert := .line 3 1 1 2 .contra (.line 1 1 2 2 .contra .contra .contra (.line 4 2 1 1 .contra (.line 0 2 1 1 .contra cn759 .contra .contra) .contra .contra)) .contra .contra
private def cn767 : Cert := .line 0 2 1 2 .contra .contra (.line 1 2 1 2 .contra .contra (.line 4 0 3 0 .contra .contra (.line 2 1 1 1 .contra .contra cn763 .contra) .contra) .contra) .contra
private def cn771 : Cert := .line 3 2 3 1 .contra .contra (.line 0 3 1 0 (.line 3 0 3 1 (.line 2 0 3 1 .contra .contra .contra .contra) .contra .contra .contra) .contra .contra .contra) .contra
private def cn775 : Cert := .line 0 2 0 1 (.line 1 0 0 1 .contra .contra (.line 4 2 0 1 (.line 0 3 1 2 .contra .contra cn771 .contra) .contra .contra .contra) .contra) .contra .contra .contra
private def cn779 : Cert := .line 0 2 2 2 .contra .contra .contra (.line 3 3 2 2 .contra .contra (.line 0 2 2 1 .contra .contra (.line 2 2 2 1 .contra .contra cn775 .contra) .contra) .contra)
private def cn783 : Cert := .line 0 0 1 2 .contra .contra .contra (.line 1 3 1 2 (.line 0 2 1 1 .contra (.line 2 1 2 1 .contra cn779 .contra .contra) .contra .contra) .contra .contra .contra)
private def cn789 : Cert := .line 3 1 0 2 .contra .contra .contra (.line 4 3 1 2 .contra (.line 2 1 0 3 .contra .contra (.line 1 0 1 2 cn767 .contra (.line 2 0 2 2 .contra (.line 3 0 2 1 .contra .contra cn783 .contra) .contra .contra) .contra) .contra) .contra .contra)
private def cn793 : Cert := .line 2 1 0 0 .contra (.line 4 3 0 3 .contra (.line 2 1 0 1 .contra .contra .contra (.line 1 1 3 1 cn789 .contra .contra .contra)) .contra .contra) .contra .contra
private def cn797 : Cert := .line 1 2 1 1 (.line 3 2 0 1 .contra (.line 0 0 1 0 .contra (.line 1 1 1 0 cn793 .contra .contra .contra) .contra .contra) .contra .contra) .contra .contra .contra
private def cn801 : Cert := .line 0 2 1 0 .contra .contra .contra (.line 3 3 2 1 (.line 2 3 2 0 .contra (.line 0 0 1 1 .contra (.line 1 1 1 1 cn746 .contra .contra .contra) cn797 .contra) .contra .contra) .contra .contra .contra)
private def cn805 : Cert := .line 0 0 2 1 (.line 2 0 0 1 .contra .contra (.line 4 0 2 1 (.line 1 3 1 0 .contra .contra cn801 .contra) .contra .contra .contra) .contra) .contra .contra .contra
private def cn809 : Cert := .line 0 0 1 3 .contra (.line 3 1 0 1 .contra .contra .contra (.line 0 0 1 0 .contra .contra (.line 4 2 3 2 .contra .contra .contra .contra) .contra)) .contra .contra
private def cn813 : Cert := .line 0 3 1 3 (.line 1 0 1 3 .contra .contra .contra (.line 0 1 1 3 .contra .contra .contra (.line 1 3 1 3 .contra cn809 .contra .contra))) .contra .contra .contra
private def cn817 : Cert := .line 2 3 1 1 .contra .contra (.line 3 3 1 2 .contra (.line 1 3 2 0 (.line 4 1 3 1 .contra .contra .contra cn813) .contra .contra .contra) .contra .contra) .contra
private def cn821 : Cert := .line 4 0 0 2 .contra .contra .contra (.line 3 1 3 3 .contra .contra .contra (.line 2 1 3 3 .contra .contra .contra (.line 4 2 2 2 .contra cn817 .contra .contra)))
private def cn825 : Cert := .line 0 3 3 0 (.line 2 3 3 1 .contra .contra .contra (.line 0 3 3 1 .contra .contra .contra (.line 1 3 3 1 .contra .contra .contra cn821))) .contra .contra .contra
private def cn829 : Cert := .line 0 3 1 0 .contra .contra .contra (.line 2 3 3 0 .contra (.line 3 3 3 1 (.line 2 0 3 0 .contra .contra .contra cn825) .contra .contra .contra) .contra .contra)
private def cn836 : Cert := .line 3 1 2 3 .contra .contra (.line 2 1 2 2 .contra .contra .contra (.line 4 1 2 1 .contra (.line 1 0 2 1 cn805 .contra .contra (.line 0 3 2 1 (.line 3 0 3 2 .contra (.line 4 0 2 1 .contra .contra .contra cn829) .contra .contra) .contra .contra .contra)) .contra .contra)) .contra
private def cn840 : Cert := .line 1 2 0 3 (.line 2 2 0 3 (.line 4 2 2 1 .contra .contra (.line 1 1 3 2 .contra (.line 0 1 3 2 .contra cn729 .contra .contra) cn836 .contra) .contra) .contra .contra .contra) .contra .contra .contra
private def cn844 : Cert := .line 2 1 0 2 (.line 4 3 3 1 .contra (.line 3 1 0 0 .contra .contra (.line 0 0 0 3 .contra .contra cn840 .contra) .contra) .contra .contra) .contra .contra .contra
private def cn849 : Cert := .line 3 3 2 3 (.line 1 0 1 2 .contra .contra .contra (.line 2 0 3 2 .contra (.line 4 3 0 2 .contra .contra .contra .contra) .contra .contra)) .contra .contra .contra
private def cn853 : Cert := .line 4 0 1 2 .contra (.line 0 0 1 2 .contra .contra .contra (.line 4 1 2 3 .contra .contra .contra (.line 0 2 3 0 .contra .contra .contra cn849))) .contra .contra
private def cn857 : Cert := .line 4 2 2 1 .contra .contra .contra (.line 3 1 3 3 .contra .contra .contra (.line 2 1 3 3 .contra .contra .contra (.line 1 1 2 3 .contra cn853 .contra .contra)))
private def cn864 : Cert := .line 2 3 2 2 (.line 0 2 3 2 (.line 1 0 3 2 .contra .contra (.line 2 0 1 2 .contra .contra .contra .contra) .contra) .contra .contra .contra) .contra .contra .contra
private def cn868 : Cert := .line 1 1 2 0 .contra .contra .contra (.line 0 0 2 0 .contra .contra (.line 4 2 0 2 .contra .contra (.line 0 2 0 2 .contra .contra .contra cn864) .contra) .contra)
private def cn872 : Cert := .line 1 1 0 2 .contra (.line 4 0 3 1 .contra (.line 0 1 0 2 .contra (.line 0 3 2 0 .contra cn868 .contra .contra) .contra .contra) .contra .contra) .contra .contra
private def cn876 : Cert := .line 1 2 1 2 .contra .contra (.line 4 0 3 0 .contra .contra (.line 2 2 2 2 .contra (.line 3 1 1 0 .contra .contra cn872 .contra) .contra .contra) .contra) .contra
private def cn880 : Cert := .line 0 0 1 0 .contra .contra .contra (.line 1 2 1 0 .contra .contra .contra (.line 3 2 3 1 (.line 2 2 3 0 .contra cn876 .contra .contra) .contra .contra .contra))
private def cn884 : Cert := .line 2 1 1 0 .contra (.line 3 3 0 1 (.line 2 3 0 0 .contra (.line 4 1 2 1 .contra .contra .contra cn880) .contra .contra) .contra .contra .contra) .contra .contra
private def cn888 : Cert := .line 0 1 1 2 .contra (.line 1 1 1 2 .contra (.line 3 1 1 1 .contra .contra (.line 0 1 1 0 .contra .contra .contra cn857) .contra) .contra .contra) .contra (.line 1 3 1 2 .contra (.line 3 3 1 1 .contra .contra (.line 0 1 1 0 .contra cn884 .contra .contra) .contra) .contra .contra)
private def cn892 : Cert := .line 2 0 2 0 .contra (.line 1 0 3 0 .contra .contra .contra (.line 0 3 3 0 (.line 4 3 3 0 cn888 .contra .contra .contra) .contra .contra .contra)) .contra .contra
private def cn898 : Cert := .line 3 1 0 3 .contra (.line 0 0 3 0 .contra .contra .contra (.line 3 3 0 3 (.line 0 0 3 2 .contra .contra .contra .contra) .contra .contra .contra)) .contra .contra
private def cn902 : Cert := .line 2 1 1 3 .contra .contra (.line 0 1 3 3 .contra .contra .contra (.line 1 3 3 3 .contra (.line 2 3 0 3 .contra .contra .contra .contra) .contra .contra)) .contra
private def cn906 : Cert := .line 4 1 3 0 .contra (.line 1 1 2 1 .contra .contra .contra (.line 3 1 3 2 .contra (.line 1 1 2 3 .contra cn902 .contra .contra) .contra .contra)) .contra .contra
private def cn910 : Cert := .line 1 1 3 1 cn898 (.line 2 1 1 1 .contra .contra .contra (.line 1 1 0 1 .contra .contra (.line 2 1 2 1 cn906 .contra .contra .contra) .contra)) .contra .contra
private def cn914 : Cert := .line 1 0 3 2 .contra (.line 4 3 1 2 .contra .contra (.line 3 2 1 3 (.line 1 2 3 0 .contra cn910 .contra .contra) .contra .contra .contra) .contra) .contra .contra
private def cn918 : Cert := .line 2 0 2 0 .contra .contra .contra (.line 4 2 3 0 (.line 4 1 3 2 (.line 3 0 1 3 .contra .contra cn914 .contra) .contra .contra .contra) .contra .contra .contra)
private def cn923 : Cert := .line 4 1 2 0 (.line 1 0 1 0 .contra .contra (.line 0 2 1 0 (.line 3 0 2 1 cn892 .contra .contra .contra) .contra .contra .contra) (.line 0 3 1 0 (.line 3 0 3 1 (.line 4 3 1 0 cn918 .contra .contra .contra) .contra .contra .contra) .contra .contra .contra)) .contra .contra .contra
private def cn930 : Cert := .line 2 0 0 2 .contra .contra (.line 0 0 1 2 .contra .contra .contra (.line 4 1 2 3 .contra .contra .contra (.line 3 0 1 2 .contra .contra .contra .contra))) .contra
private def cn934 : Cert := .line 0 0 3 2 .contra (.line 1 0 3 2 .contra (.line 2 0 1 2 .contra .contra .contra (.line 1 0 2 2 cn930 .contra .contra .contra)) .contra .contra) .contra .contra
private def cn938 : Cert := .line 0 3 3 0 .contra (.line 1 1 3 0 .contra .contra .contra (.line 3 1 0 3 .contra .contra (.line 2 1 0 2 .contra .contra .contra cn934) .contra)) .contra .contra
private def cn942 : Cert := .line 1 0 2 1 .contra .contra (.line 3 0 2 2 .contra (.line 4 0 0 3 .contra .contra .contra (.line 3 3 3 3 .contra .contra cn938 .contra)) .contra .contra) .contra
private def cn946 : Cert := .line 1 0 0 3 .contra .contra .contra (.line 2 0 1 3 .contra .contra .contra (.line 0 1 3 3 (.line 2 3 1 3 .contra .contra .contra .contra) .contra .contra .contra))
private def cn950 : Cert := .line 3 3 1 0 (.line 1 2 3 2 .contra .contra (.line 4 0 1 0 .contra .contra (.line 0 3 0 3 cn946 .contra .contra .contra) .contra) .contra) .contra .contra .contra
private def cn954 : Cert := .line 4 1 2 3 .contra .contra (.line 0 3 0 0 .contra (.line 1 1 0 0 .contra .contra .contra (.line 0 1 0 0 .contra .contra .contra cn950)) .contra .contra) .contra
private def cn958 : Cert := .line 3 2 1 3 (.line 2 2 1 0 .contra .contra .contra (.line 1 2 0 1 .contra .contra .contra (.line 3 2 3 0 .contra cn954 .contra .contra))) .contra .contra .contra
private def cn962 : Cert := .line 3 1 0 3 (.line 4 3 2 3 .contra (.line 1 1 3 0 (.line 0 1 3 0 .contra .contra cn958 .contra) .contra .contra .contra) .contra .contra) .contra .contra .contra
private def cn966 : Cert := .line 3 1 3 3 .contra .contra (.line 0 3 3 0 .contra .contra .contra (.line 1 3 3 0 .contra .contra .contra (.line 2 3 3 0 .contra .contra .contra cn962))) .contra
private def cn970 : Cert := .line 2 2 2 1 .contra .contra (.line 4 0 0 3 .contra .contra (.line 0 3 3 2 .contra (.line 1 1 3 2 .contra .contra .contra cn966) .contra .contra) .contra) .contra
private def cn974 : Cert := .line 1 0 3 0 .contra .contra (.line 3 0 2 3 (.line 4 2 3 0 (.line 0 2 2 1 cn942 .contra cn970 .contra) .contra .contra .contra) .contra .contra .contra) .contra
private def cn978 : Cert := .line 0 1 1 0 (.line 3 0 1 1 (.line 4 1 1 0 (.line 2 0 1 0 .contra cn974 .contra .contra) .contra .contra .contra) .contra .contra .contra) .contra .contra .contra
private def cn982 : Cert := .line 3 3 0 1 .contra .contra .contra (.line 0 0 1 0 .contra (.line 3 1 0 1 (.line 0 0 1 2 .contra .contra .contra .contra) .contra .contra .contra) .contra .contra)
private def cn986 : Cert := .line 2 3 3 1 .contra .contra (.line 0 3 1 1 .contra (.line 1 1 1 1 .contra .contra .contra (.line 2 1 0 1 .contra .contra .contra .contra)) .contra .contra) .contra
private def cn990 : Cert := .line 4 3 1 0 .contra .contra .contra (.line 1 3 2 3 .contra (.line 3 3 1 2 .contra .contra .contra (.line 1 3 2 1 .contra .contra .contra cn986)) .contra .contra)
private def cn994 : Cert := .line 1 3 1 3 cn982 .contra .contra (.line 2 3 3 3 .contra (.line 1 3 0 3 .contra .contra (.line 2 3 2 3 cn990 .contra .contra .contra) .contra) .contra .contra)
private def cn998 : Cert := .line 1 2 1 0 .contra .contra .contra (.line 4 3 1 2 (.line 3 0 3 1 .contra .contra (.line 1 0 1 2 .contra .contra .contra cn994) .contra) .contra .contra .contra)
private def cn1002 : Cert := .line 3 0 1 3 (.line 4 1 3 0 (.line 4 1 3 2 .contra .contra (.line 3 2 3 1 cn998 .contra .contra .contra) .contra) .contra .contra .contra) .contra .contra .contra
private def cn1009 : Cert := .line 3 0 3 2 (.line 2 0 3 0 .contra .contra (.line 4 3 2 0 (.line 1 0 1 0 .contra cn978 (.line 4 2 1 0 (.line 2 0 1 0 .contra .contra .contra (.line 0 1 3 0 cn1002 .contra .contra .contra)) .contra .contra .contra) .contra) .contra .contra .contra) .contra) .contra .contra .contra
private def cn1013 : Cert := .line 1 1 0 3 (.line 2 1 0 3 (.line 4 3 3 2 .contra (.line 1 0 2 0 .contra (.line 0 1 2 0 (.line 3 0 1 2 (.line 2 0 1 0 .contra .contra cn923 .contra) .contra .contra .contra) .contra .contra .contra) .contra cn1009) .contra .contra) .contra .contra .contra) .contra .contra .contra
private def cn1019 : Cert := .line 4 1 1 2 .contra .contra .contra (.line 3 3 0 0 .contra (.line 0 0 0 2 .contra (.line 1 1 0 2 cn844 .contra .contra .contra) (.line 2 2 0 2 (.line 4 2 2 0 .contra .contra (.line 3 1 0 0 .contra .contra .contra cn1013) .contra) .contra .contra .contra) .contra) .contra .contra)
private def cn1023 : Cert := .line 4 0 0 0 (.line 0 0 0 1 .contra (.line 1 1 0 1 cn234 .contra .contra .contra) (.line 1 2 0 1 (.line 2 2 0 1 cn639 .contra .contra .contra) .contra .contra .contra) (.line 1 3 0 1 (.line 2 3 0 1 cn1019 .contra .contra .contra) .contra .contra .contra)) .contra .contra .contra
private def cn1027 : Cert := .line 0 0 0 0 (.line 1 0 0 0 (.line 2 0 0 0 (.line 3 0 0 0 cn1023 .contra .contra .contra) .contra .contra .contra) .contra .contra .contra) .contra .contra .contra

private lemma cert_valid : checkCert initSt cn1027 = true := by decide

theorem not_c4_four_colorable_four :
    ¬ (diagGraph (Multiplicative (ZMod 4)) 4).Colorable 4 := by
  rintro ⟨C⟩
  let c0 : Fin 4 := C (ptToVert (0, 0, 0, 0))
  let P : Pt → Bool := fun p => decide (C (ptToVert p) = c0)
  have hLines : ∀ dir a b c,
      ExactOne4 P (linePt dir a b c 0) (linePt dir a b c 1)
                  (linePt dir a b c 2) (linePt dir a b c 3) := by
    intro dir a b c
    exact fin4_exact_one c0
      (C (ptToVert (linePt dir a b c 0)))
      (C (ptToVert (linePt dir a b c 1)))
      (C (ptToVert (linePt dir a b c 2)))
      (C (ptToVert (linePt dir a b c 3)))
      (C.valid (linePt_adj dir a b c (by decide)))
      (C.valid (linePt_adj dir a b c (by decide)))
      (C.valid (linePt_adj dir a b c (by decide)))
      (C.valid (linePt_adj dir a b c (by decide)))
      (C.valid (linePt_adj dir a b c (by decide)))
      (C.valid (linePt_adj dir a b c (by decide)))
  have hEmpty : soundSt P emptySt := by
    intro q b hq
    rcases q with ⟨q0, q1, q2, q3⟩
    simp [getSt, emptySt, get4_fill4] at hq
  have hP0 : P (0, 0, 0, 0) = true := decide_eq_true rfl
  obtain ⟨stInit, hInitEq, hInitSound⟩ := updPt_of_sound hEmpty hP0
  have hStEq : stInit = initSt := by
    have : updPt (0, 0, 0, 0) true emptySt = some initSt := rfl
    rw [this] at hInitEq
    injection hInitEq with h'
    exact h'.symm
  rw [hStEq] at hInitSound
  exact checkCert_sound hLines cn1027 initSt hInitSound cert_valid

theorem c4_four_chromaticNumber_eq_five :
    (diagGraph (Multiplicative (ZMod 4)) 4).chromaticNumber = 5 := by
  have h5 : (5 : ℕ∞) = (4 : ℕ) + 1 := rfl
  rw [h5, SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨c4_four_colorable_five, not_c4_four_colorable_four⟩

end ProofImpl

/-- Standalone proof of `¬ BoundAlwaysAttained` via the lookup-tree 5-colouring in `ExactChi5`. -/
theorem ExactChi5.bound_not_always_attained : ¬ BoundAlwaysAttained := by
  intro hAll
  have heq :
      (diagGraph (Multiplicative (ZMod 4)) 4).chromaticNumber =
        (diagGraph (Multiplicative (ZMod 4)) 2).chromaticNumber :=
    hAll (Multiplicative (ZMod 4)) 4 ⟨2, rfl⟩ (by omega) not_hasCompleteMapping_c4
  have hle4 : (diagGraph (Multiplicative (ZMod 4)) 4).chromaticNumber ≤ (5 : ℕ) :=
    c4_four_colorable_five.chromaticNumber_le
  rw [heq] at hle4
  exact not_c4_two_colorable_five (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle4)

end BaileyCameronPraegerSchneider200710726P83

end
