module

public import BaileyCameron.Statement

@[expose] public section

/-!
# Specification Sanity & Source-Paper Anchor Theorems (`arXiv:2007.10726v2`)

Verifies that the definitions `diagGraph`, `HasCompleteMapping`, and `BoundAlwaysAttained`
in `BaileyCameron/Statement.lean` faithfully capture Sections 7.1–7.2 and Section 8 of
R. A. Bailey, P. J. Cameron, C. E. Praeger, and C. Schneider, "The geometry of diagonal groups",
*Transactions of the American Mathematical Society* 375 (2022), 5259–5311 (`arXiv:2007.10726v2`):

1. **Anchor 1 (Section 2.2 p. 10 & Section 7.2 p. 46):** `Γ_D(C₂, 2) = K₄` (`⊤`) and `χ(C₂, 2) = 4`.
2. **Anchor 2 (Section 7.2 Definition 7.3 & Theorem 7.4, p. 45):** `C₂` has no complete mapping,
   whereas `C₃` has a complete mapping (`φ = id`).
3. **Anchor 3 (Section 7.2 p. 46, Paige / complete-mapping colouring):** For *every* group `T`
   (including non-abelian and infinite groups), `HasCompleteMapping T` yields a proper `T`-colouring
   `[t₀, t₁] ↦ t₀⁻¹ · (t₁ · φ(t₁))` of `Γ_D(T, 2)`, cross-validating `HasCompleteMapping` against
   the left-multiplication orientation `s i = x * t i` of `diagGraph`.
4. **Anchor 4 (Theorem 7.5(a) odd `m = 3`, PDF p. 45–46):** For *every* group `T`,
   `[t₀, t₁, t₂] ↦ t₀ · t₁⁻¹ · t₂` is a proper `T`-colouring of `Γ_D(T, 3)`, and `χ(C₄, 3) = 4`.
5. **Anchor 5 (Theorem 7.6 & Theorem 7.5(b), PDF p. 46):** For *every* group `T` and `m : ℕ`,
   `[t₀, t₁, t₂, t₃, …] ↦ [t₀ · t₁⁻¹ · t₂, t₃, …]` is a graph homomorphism
   `Γ_D(T, m + 3) →g Γ_D(T, m + 1)`, and hence `χ(T, m) ≤ χ(T, 2)` for every group `T` and every
   even `m ≥ 2` (the exact bound whose attainment `BoundAlwaysAttained` tests).
6. **Anchor 6 (Section 8, Problem 8.3 remark, PDF p. 48):** `χ(C₄, 2) = 6`.
-/

namespace BaileyCameronPraegerSchneider200710726P83

section Anchors

private abbrev C4S : Type := Multiplicative (ZMod 4)

private def diagRel (T : Type) [Group T] (m : ℕ) (t s : Fin m → T) : Prop :=
  (∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : T, ∀ i, s i = x * t i)

private lemma sum_eq_of_bijective {α β γ : Type*} [Fintype α] [Fintype β] [AddCommMonoid γ]
    (f : α → β) (hf : Function.Bijective f) (g : β → γ) :
    (∑ x : α, g (f x)) = ∑ y : β, g y := by
  simpa using Equiv.sum_comp (Equiv.ofBijective f hf) g

/-! ### Anchor 1: `Γ_D(C₂, 2) = K₄` and `χ(C₂, 2) = 4` -/

private lemma zmod2_add_one_of_ne : ∀ a b : ZMod 2, a ≠ b → b = 1 + a := by decide

theorem anchor1_c2_two_eq_top :
    diagGraph (Multiplicative (ZMod 2)) 2 = ⊤ := by
  ext u v
  simp only [diagGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj, ne_eq]
  constructor
  · exact fun h => h.1
  · intro huv
    refine ⟨huv, Or.inl ?_⟩
    by_cases h0 : u 0 = v 0
    · refine Or.inl ⟨1, fun j hj => ?_⟩
      fin_cases j
      · exact h0
      · exact absurd rfl hj
    · by_cases h1 : u 1 = v 1
      · refine Or.inl ⟨0, fun j hj => ?_⟩
        fin_cases j
        · exact absurd rfl hj
        · exact h1
      · refine Or.inr ⟨Multiplicative.ofAdd (1 : ZMod 2), fun i => ?_⟩
        fin_cases i
        · apply Multiplicative.toAdd.injective
          simpa using zmod2_add_one_of_ne (Multiplicative.toAdd (u 0))
            (Multiplicative.toAdd (v 0)) (fun h => h0 (Multiplicative.toAdd.injective h))
        · apply Multiplicative.toAdd.injective
          simpa using zmod2_add_one_of_ne (Multiplicative.toAdd (u 1))
            (Multiplicative.toAdd (v 1)) (fun h => h1 (Multiplicative.toAdd.injective h))

theorem anchor1_c2_two_chromaticNumber :
    (diagGraph (Multiplicative (ZMod 2)) 2).chromaticNumber = 4 := by
  rw [anchor1_c2_two_eq_top, SimpleGraph.chromaticNumber_top]
  have hcard : Fintype.card (Fin 2 → Multiplicative (ZMod 2)) = 4 := by simp
  rw [hcard]
  rfl

/-! ### Anchor 2: `¬ HasCompleteMapping C₂` and `HasCompleteMapping C₃` -/

private lemma not_hasCompleteMapping_zmod {n : ℕ} [NeZero n]
    (hsum : (∑ x : ZMod n, x) ≠ 0) :
    ¬ HasCompleteMapping (Multiplicative (ZMod n)) := by
  rintro ⟨φ, hφ, hψ⟩
  let f : ZMod n → ZMod n := fun x => Multiplicative.toAdd (φ (Multiplicative.ofAdd x))
  let p : ZMod n → ZMod n := fun x =>
    Multiplicative.toAdd (Multiplicative.ofAdd x * φ (Multiplicative.ofAdd x))
  have hf : Function.Bijective f :=
    Multiplicative.toAdd.bijective.comp (hφ.comp Multiplicative.ofAdd.bijective)
  have hp : Function.Bijective p :=
    Multiplicative.toAdd.bijective.comp (hψ.comp Multiplicative.ofAdd.bijective)
  have hpf : ∀ x : ZMod n, p x = x + f x := fun x => by simp [p, f]
  have hs_f : (∑ x : ZMod n, f x) = ∑ y : ZMod n, y := sum_eq_of_bijective f hf id
  have hs_p : (∑ x : ZMod n, p x) = ∑ y : ZMod n, y := sum_eq_of_bijective p hp id
  have hdouble : (∑ y : ZMod n, y) + (∑ y : ZMod n, y) = (∑ y : ZMod n, y) + 0 := by
    rw [add_zero]
    calc
      (∑ y : ZMod n, y) + (∑ y : ZMod n, y) = (∑ x : ZMod n, x) + (∑ x : ZMod n, f x) := by
        rw [hs_f]
      _ = ∑ x : ZMod n, (x + f x) := Finset.sum_add_distrib.symm
      _ = ∑ x : ZMod n, p x := by simp [hpf]
      _ = ∑ y : ZMod n, y := hs_p
  exact hsum (add_left_cancel hdouble)

theorem anchor2_not_hasCompleteMapping_c2 :
    ¬ HasCompleteMapping (Multiplicative (ZMod 2)) :=
  not_hasCompleteMapping_zmod (by decide)

private lemma zmod3_double_inj : ∀ a b : ZMod 3, a + a = b + b → a = b := by decide

theorem anchor2_hasCompleteMapping_c3 :
    HasCompleteMapping (Multiplicative (ZMod 3)) := by
  refine ⟨id, Function.bijective_id, ?_⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y hxy => ?_, rfl⟩
  apply Multiplicative.toAdd.injective
  exact zmod3_double_inj _ _ (by simpa using congrArg Multiplicative.toAdd hxy)

/-! ### Anchor 3: Complete mapping yields `|T|`-colouring of `Γ_D(T, 2)` (Paper p. 46) -/

private lemma completeMapping_rel_ne {T : Type} [Group T] {φ : T → T}
    (hφ : Function.Bijective φ) (hψ : Function.Bijective fun x => x * φ x)
    {t s : Fin 2 → T} (hne : t ≠ s) (hr : diagRel T 2 t s) :
    (t 0)⁻¹ * (t 1 * φ (t 1)) ≠ (s 0)⁻¹ * (s 1 * φ (s 1)) := by
  rcases hr with ⟨i, hi⟩ | ⟨x, hx⟩
  · have hti : t i ≠ s i := by
      intro heq
      apply hne
      ext j
      by_cases hj : j = i
      · subst hj; exact heq
      · exact hi j hj
    fin_cases i
    · have h1 : t 1 = s 1 := hi 1 (by decide)
      intro heq
      rw [h1] at heq
      exact hti (inv_inj.mp (mul_right_cancel heq))
    · have h0 : t 0 = s 0 := hi 0 (by decide)
      intro heq
      rw [h0] at heq
      exact hti (hψ.injective (mul_left_cancel heq))
  · have hx1 : x ≠ 1 := by
      intro hx1
      apply hne
      ext j
      simp [hx j, hx1]
    intro heq
    have hcalc : (s 0)⁻¹ * (s 1 * φ (s 1)) = (t 0)⁻¹ * (t 1 * φ (x * t 1)) := by
      simp [hx 0, hx 1, mul_inv_rev, mul_assoc]
    rw [hcalc] at heq
    have hφeq : φ (t 1) = φ (x * t 1) :=
      mul_left_cancel (mul_left_cancel heq)
    have hxt : 1 * t 1 = x * t 1 := by
      rw [one_mul]
      exact hφ.injective hφeq
    exact hx1 (mul_right_cancel hxt).symm

theorem anchor3_colorable_two_of_hasCompleteMapping (T : Type) [Group T] [Fintype T]
    (hcm : HasCompleteMapping T) :
    (diagGraph T 2).Colorable (Fintype.card T) := by
  rcases hcm with ⟨φ, hφ, hψ⟩
  let C : (diagGraph T 2).Coloring T :=
    SimpleGraph.Coloring.mk (fun t => (t 0)⁻¹ * (t 1 * φ (t 1))) (by
      intro t s hadj
      rw [diagGraph, SimpleGraph.fromRel_adj] at hadj
      rcases hadj with ⟨hne, hr | hr⟩
      · exact completeMapping_rel_ne hφ hψ hne hr
      · exact (completeMapping_rel_ne hφ hψ hne.symm hr).symm)
  exact C.colorable

/-! ### Anchor 4: Theorem 7.5(a) odd `m = 3` colouring for arbitrary `T` & `χ(C₄, 3) = 4` -/

private lemma oddThree_rel_ne {T : Type} [Group T] {t s : Fin 3 → T}
    (hne : t ≠ s) (hr : diagRel T 3 t s) :
    t 0 * (t 1)⁻¹ * t 2 ≠ s 0 * (s 1)⁻¹ * s 2 := by
  rcases hr with ⟨i, hi⟩ | ⟨x, hx⟩
  · have hti : t i ≠ s i := by
      intro heq
      apply hne
      ext j
      by_cases hj : j = i
      · subst hj; exact heq
      · exact hi j hj
    fin_cases i
    · have h1 : t 1 = s 1 := hi 1 (by decide)
      have h2 : t 2 = s 2 := hi 2 (by decide)
      intro heq
      rw [h1, h2] at heq
      exact hti (mul_right_cancel (mul_right_cancel heq))
    · have h0 : t 0 = s 0 := hi 0 (by decide)
      have h2 : t 2 = s 2 := hi 2 (by decide)
      intro heq
      rw [h0, h2] at heq
      exact hti (inv_inj.mp (mul_left_cancel (mul_right_cancel heq)))
    · have h0 : t 0 = s 0 := hi 0 (by decide)
      have h1 : t 1 = s 1 := hi 1 (by decide)
      intro heq
      rw [h0, h1] at heq
      exact hti (mul_left_cancel heq)
  · have hx1 : x ≠ 1 := by
      intro hx1
      apply hne
      ext j
      simp [hx j, hx1]
    intro heq
    have hcalc : s 0 * (s 1)⁻¹ * s 2 = x * (t 0 * (t 1)⁻¹ * t 2) := by
      simp [hx 0, hx 1, hx 2, mul_inv_rev, mul_assoc]
    rw [hcalc] at heq
    have heq1 : 1 * (t 0 * (t 1)⁻¹ * t 2) = x * (t 0 * (t 1)⁻¹ * t 2) := by
      rw [one_mul]
      exact heq
    exact hx1 (mul_right_cancel heq1).symm

def anchor4_odd_three_coloring (T : Type) [Group T] : (diagGraph T 3).Coloring T :=
  SimpleGraph.Coloring.mk (fun t => t 0 * (t 1)⁻¹ * t 2) (by
    intro t s hadj
    rw [diagGraph, SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨hne, hr | hr⟩
    · exact oddThree_rel_ne hne hr
    · exact (oddThree_rel_ne hne.symm hr).symm)

theorem anchor4_c4_three_chromaticNumber :
    (diagGraph (Multiplicative (ZMod 4)) 3).chromaticNumber = 4 := by
  apply le_antisymm
  · have hcol : (diagGraph C4S 3).Colorable (Fintype.card C4S) :=
      (anchor4_odd_three_coloring C4S).colorable
    have hcard : Fintype.card C4S = 4 := by decide
    rw [hcard] at hcol
    exact hcol.chromaticNumber_le
  · let line : C4S → (Fin 3 → C4S) := fun a => Fin.cons a (fun _ => 1)
    have hclic : Pairwise fun a b => (diagGraph C4S 3).Adj (line a) (line b) := by
      intro a b hab
      refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨?_, Or.inl (Or.inl ⟨0, fun j hj => ?_⟩)⟩
      · intro heq
        exact hab (by simpa [line] using congrFun heq 0)
      · cases j using Fin.cases with
        | zero => exact absurd rfl hj
        | succ k => rfl
    have hcard : (4 : ℕ) ≤ Nat.card C4S := by
      have : Nat.card C4S = 4 := by simp [C4S]
      omega
    exact SimpleGraph.le_chromaticNumber_of_pairwise_adj hcard line hclic

/-! ### Anchor 5: Theorem 7.6 Homomorphism & Theorem 7.5(b) Bound (`χ(T, m) ≤ χ(T, 2)`) -/

def stepDown {T : Type} [Group T] {m : ℕ} (t : Fin (m + 3) → T) : Fin (m + 1) → T :=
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

def anchor5_stepDownHom (T : Type) [Group T] (m : ℕ) :
    diagGraph T (m + 3) →g diagGraph T (m + 1) where
  toFun := stepDown
  map_rel' {t s} hadj := by
    rw [diagGraph, SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨hne, hr | hr⟩
    · exact stepDown_adj_of_rel hne hr
    · exact (stepDown_adj_of_rel hne.symm hr).symm

theorem anchor5_thm75b_bound (T : Type) [Group T] (m : ℕ) (heven : Even m) (hm2 : 2 ≤ m) :
    (diagGraph T m).chromaticNumber ≤ (diagGraph T 2).chromaticNumber := by
  rcases heven with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : (diagGraph T ((2 * d + 1) + 3)).chromaticNumber ≤
        (diagGraph T ((2 * d + 1) + 1)).chromaticNumber :=
      SimpleGraph.chromaticNumber_mono_of_hom (anchor5_stepDownHom T (2 * d + 1))
    have heq1 : (2 * d + 1) + 3 = (d + 1 + 1) + (d + 1 + 1) := by omega
    have heq2 : (2 * d + 1) + 1 = (d + 1) + (d + 1) := by omega
    rw [← heq1]
    exact le_trans hstep (by rw [heq2]; exact ih (by omega) (by omega))

/-! ### Anchor 6: `χ(C₄, 2) = 6` (Section 8, Problem 8.3 remark, PDF p. 48) -/

private def pick4S {α : Type} (x0 x1 x2 x3 : α) : Fin 4 → α
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1
  | ⟨2, _⟩ => x2
  | _ => x3

private def faddS : Fin 4 → Fin 4 → Fin 4 :=
  pick4S (pick4S 0 1 2 3) (pick4S 1 2 3 0) (pick4S 2 3 0 1) (pick4S 3 0 1 2)

private def colC4Two : Fin 4 → Fin 4 → Fin 6 :=
  pick4S (pick4S 4 0 5 1) (pick4S 0 1 4 2) (pick4S 1 5 2 3) (pick4S 2 4 3 0)

private def ztoFin4S (z : ZMod 4) : Fin 4 := ⟨z.val, ZMod.val_lt z⟩
private def toFin4S (x : C4S) : Fin 4 := ztoFin4S (Multiplicative.toAdd x)

private lemma toFin4S_inj {x y : C4S} (h : toFin4S x = toFin4S y) : x = y := by
  apply Multiplicative.toAdd.injective
  exact ZMod.val_injective 4 (congrArg Fin.val h)

private lemma ztoFin4S_add : ∀ a b : ZMod 4, ztoFin4S (a + b) = faddS (ztoFin4S a) (ztoFin4S b) := by
  decide

private lemma ztoFin4S_ne_zero : ∀ a : ZMod 4, a ≠ 0 → ztoFin4S a ≠ 0 := by decide

private lemma colC4Two_ne_0 : ∀ a a' b : Fin 4, a ≠ a' → colC4Two a b ≠ colC4Two a' b := by decide
private lemma colC4Two_ne_1 : ∀ a b b' : Fin 4, b ≠ b' → colC4Two a b ≠ colC4Two a b' := by decide
private lemma colC4Two_ne_d :
    ∀ x a b : Fin 4, x ≠ 0 → colC4Two a b ≠ colC4Two (faddS x a) (faddS x b) := by decide

private lemma c4_two_colorable_six :
    (diagGraph C4S 2).Colorable 6 := by
  let c : (Fin 2 → C4S) → Fin 6 := fun t => colC4Two (toFin4S (t 0)) (toFin4S (t 1))
  have hrel : ∀ {t s : Fin 2 → C4S}, t ≠ s → diagRel C4S 2 t s → c t ≠ c s := by
    intro t s hne hr
    rcases hr with ⟨i, hi⟩ | ⟨x, hx⟩
    · have hti : t i ≠ s i := by
        intro heq; apply hne; ext j
        by_cases hj : j = i
        · subst hj; exact heq
        · exact hi j hj
      have hfi : toFin4S (t i) ≠ toFin4S (s i) := fun h => hti (toFin4S_inj h)
      fin_cases i
      · have h1 : t 1 = s 1 := hi 1 (by decide)
        dsimp only [c]; rw [h1]
        exact colC4Two_ne_0 _ _ _ hfi
      · have h0 : t 0 = s 0 := hi 0 (by decide)
        dsimp only [c]; rw [h0]
        exact colC4Two_ne_1 _ _ _ hfi
    · have hx1 : x ≠ 1 := by
        intro hx1; apply hne; ext j; simp [hx j, hx1]
      have hfx : toFin4S x ≠ 0 :=
        ztoFin4S_ne_zero (Multiplicative.toAdd x) (fun h => hx1 (Multiplicative.toAdd.injective h))
      have hm0 : toFin4S (s 0) = faddS (toFin4S x) (toFin4S (t 0)) := by
        rw [hx 0]; exact ztoFin4S_add (Multiplicative.toAdd x) (Multiplicative.toAdd (t 0))
      have hm1 : toFin4S (s 1) = faddS (toFin4S x) (toFin4S (t 1)) := by
        rw [hx 1]; exact ztoFin4S_add (Multiplicative.toAdd x) (Multiplicative.toAdd (t 1))
      dsimp only [c]; rw [hm0, hm1]
      exact colC4Two_ne_d _ _ _ hfx
  refine ⟨SimpleGraph.Coloring.mk c (fun {t s} hadj => ?_)⟩
  rw [diagGraph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj with ⟨hne, hr | hr⟩
  · exact hrel hne hr
  · exact (hrel hne.symm hr).symm

private lemma not_c4_two_colorable_five :
    ¬ (diagGraph C4S 2).Colorable 5 := by
  rintro ⟨C⟩
  have hcard : Fintype.card (Fin 5) * 3 < Fintype.card (Fin 2 → C4S) := by decide
  obtain ⟨c, hc_lt⟩ :=
    Fintype.exists_lt_card_fiber_of_mul_lt_card (fun v : Fin 2 → C4S => C v) hcard
  let S : Finset (Fin 2 → C4S) := Finset.univ.filter (fun v => C v = c)
  have hS4 : 4 ≤ S.card := Nat.succ_le_of_lt hc_lt
  have hnot_adj : ∀ {u w : ↥S}, u ≠ w → ¬ (diagGraph C4S 2).Adj u.1 w.1 := by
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

theorem anchor6_c4_two_chromaticNumber :
    (diagGraph (Multiplicative (ZMod 4)) 2).chromaticNumber = 6 := by
  have h6 : (6 : ℕ∞) = (5 : ℕ) + 1 := rfl
  rw [h6, SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨c4_two_colorable_six, not_c4_two_colorable_five⟩

end Anchors

end BaileyCameronPraegerSchneider200710726P83

end
