module

public import BaileyCameron.Statement

@[expose] public section

/-!
# Unified Formal Theory & Exact Chromatic Sequences (`arXiv:2007.10726v2`, Problem 8.3)

Formalizes in Lean 4 (`v4.33.1`, Mathlib):
1. **General Diagonal Graph Theory (arbitrary finite groups `T`, abelian or non-abelian):**
   - `card_le_chromaticNumber`: clique lower bound `|T| ≤ χ(Γ_D(T, m))` for `m ≥ 1`.
   - `foldHom` & `chromaticNumber_le_two_of_even`: Theorem 7.6 homomorphism & Theorem 7.5(b) bound.
   - `chromaticNumber_odd`: Theorem 7.5(a) odd `m` (`χ(Γ_D(T, m)) = |T|`).
   - `hasCompleteMapping_iff_chromaticNumber_two`: Paige's equivalence (`HasCompleteMapping T ↔ χ(Γ_D(T, 2)) = |T|`).
   - `hasCompleteMapping_of_odd_card` & `chromaticNumber_of_odd_card`: Theorem 7.5(a) for all odd-order groups.
   - `colorable_mul_of_normal`: submultiplicativity across normal subgroups `K ◁ T`
     (cf. Goddyn–Halasz–Mahmoodian 2019, Lemma 3.1 at `m = 2`).
2. **General Obstruction Laws (`m = 2` & all even `m`):**
   - `not_colorable_card_add_one_m2_of_prod_hom_ne_one`: `φ : T →* A` (`CommGroup A`) with `∏ x, φ x ≠ 1`
     forces `¬ HasCompleteMapping T` and `|T| + 2 ≤ χ(Γ_D(T, 2))`.
   - `card_add_two_le_chromaticNumber_m2_of_two_mul_odd` & `not_colorable_card_of_two_mul_odd`: for **every**
     finite group `T` of order `2k` (`k` odd), `|T| + 2 ≤ χ(Γ_D(T, 2))` and `|T| + 1 ≤ χ(Γ_D(T, m))` for all even `m ≥ 2`.
3. **Exact Chromatic Sequences for Both Order-6 Groups (`C₆` and Non-Abelian `S₃`) Across All `m ≥ 2`:**
   - `chromaticNumber_C6_m2` (`= 8`), `chromaticNumber_C6_even_ge_four` (`= 7` for all even `m ≥ 4`).
   - `chromaticNumber_S3_m2` (`= 8`), `chromaticNumber_S3_even_ge_four` (`= 7` for all even `m ≥ 4`).
4. **Full `Syl₂(T) ≅ C₈` Collapse & `C₁₂` Rescue:**
   - `chromaticNumber_C8_m2` (`= 10`), `chromaticNumber_C8_ge_three` (`= 8` for all `m ≥ 3`).
   - `chromaticNumber_of_syl2_C8`: for **every** finite group `T` of order `8k` (`k` odd) with an element of
     order `8`, `χ(Γ_D(T, m)) = |T|` for **all** `m ≥ 3`.
   - `chromaticNumber_C12_ge_three`: `¬ HasCompleteMapping C₁₂`, `14 ≤ χ(Γ_D(C₁₂, 2))`, and
     `χ(Γ_D(C₁₂, m)) = 12` for all `m ≥ 3`.
-/

namespace BaileyCameronPraegerSchneider200710726P83

namespace CompleteTheory

/-! ## Part I: General Structural & Homomorphism Theory -/

theorem adj_of_rel {T : Type} [Group T] {m : ℕ} {t s : Fin m → T} (hne : t ≠ s)
    (h : (∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : T, ∀ i, s i = x * t i)) :
    (diagGraph T m).Adj t s := by
  rw [diagGraph, SimpleGraph.fromRel_adj]
  exact ⟨hne, Or.inl h⟩

/-- Every coordinate line is a `|T|`-clique, so `|T| ≤ χ(Γ_D(T, m))` for `m ≥ 1`. -/
theorem card_le_chromaticNumber (T : Type) [Group T] [Fintype T] {m : ℕ} (hm : 1 ≤ m) :
    (Fintype.card T : ℕ∞) ≤ (diagGraph T m).chromaticNumber := by
  let i0 : Fin m := ⟨0, by omega⟩
  let line : T → (Fin m → T) := fun a j => if j = i0 then a else 1
  have hclic : Pairwise fun a b => (diagGraph T m).Adj (line a) (line b) := by
    intro a b hab
    refine adj_of_rel ?_ (Or.inl ⟨i0, fun j hj => ?_⟩)
    · intro heq
      exact hab (by simpa [line, i0] using congrFun heq i0)
    · simp [line, hj]
  have hcard : Fintype.card T ≤ Nat.card T := by rw [Nat.card_eq_fintype_card]
  exact SimpleGraph.le_chromaticNumber_of_pairwise_adj hcard line hclic

theorem not_colorable_of_lt_card (T : Type) [Group T] [Fintype T] {m k : ℕ} (hm : 1 ≤ m)
    (hk : k < Fintype.card T) : ¬ (diagGraph T m).Colorable k := by
  intro hcol
  have hle : (diagGraph T m).chromaticNumber ≤ (k : ℕ) := hcol.chromaticNumber_le
  have hge := card_le_chromaticNumber T hm
  have hlt : ((k : ℕ) : ℕ∞) < (Fintype.card T : ℕ∞) := by exact_mod_cast hk
  exact not_lt_of_ge (le_trans hge hle) hlt

/-- The map of Theorem 7.6: `[t₀, t₁, t₂, t₃, …] ↦ [t₀ t₁⁻¹ t₂, t₃, …]`. -/
def fold {T : Type} [Group T] {n : ℕ} (t : Fin (n + 3) → T) : Fin (n + 1) → T :=
  Fin.cons (t 0 * (t 1)⁻¹ * t 2) (fun k : Fin n => t (k.addNat 3))

theorem fold_zero {T : Type} [Group T] {n : ℕ} (t : Fin (n + 3) → T) :
    fold t 0 = t 0 * (t 1)⁻¹ * t 2 := rfl

theorem fold_succ {T : Type} [Group T] {n : ℕ} (t : Fin (n + 3) → T) (k : Fin n) :
    fold t k.succ = t (k.addNat 3) := rfl

private lemma three_cases {n : ℕ} (i : Fin (n + 3)) (h3 : i.val < 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨iv, hiv⟩
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
  simp only at h3
  omega

private lemma fin3_ne (n : ℕ) :
    (0 : Fin (n + 3)) ≠ 1 ∧ (0 : Fin (n + 3)) ≠ 2 ∧ (1 : Fin (n + 3)) ≠ 2 := by
  have h2 : 2 % (n + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  simp [Fin.ext_iff, h2]

private lemma fold_rel {T : Type} [Group T] {n : ℕ} (t s : Fin (n + 3) → T) (hne : t ≠ s)
    (h : (∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : T, ∀ i, s i = x * t i)) :
    fold t ≠ fold s ∧
      ((∃ i, ∀ j, j ≠ i → fold t j = fold s j) ∨ (∃ x : T, ∀ i, fold s i = x * fold t i)) := by
  obtain ⟨h01, h02, h12⟩ := fin3_ne n
  rcases h with ⟨i, hall⟩ | ⟨x, hx⟩
  · have hi : t i ≠ s i := by
      intro h0
      apply hne
      funext j
      by_cases hj : j = i
      · rw [hj]; exact h0
      · exact hall j hj
    by_cases h3 : i.val < 3
    · have hrest : ∀ k : Fin n, t (k.addNat 3) = s (k.addNat 3) := by
        intro k
        apply hall
        intro hk
        rw [← hk] at h3
        simp at h3
      have h0 : t 0 * (t 1)⁻¹ * t 2 ≠ s 0 * (s 1)⁻¹ * s 2 := by
        intro heq
        rcases three_cases i h3 with rfl | rfl | rfl
        · rw [hall 1 h01.symm, hall 2 h02.symm] at heq
          exact hi (mul_right_cancel (mul_right_cancel heq))
        · rw [hall 0 h01, hall 2 h12.symm] at heq
          exact hi (inv_injective (mul_left_cancel (mul_right_cancel heq)))
        · rw [hall 0 h02, hall 1 h12] at heq
          exact hi (mul_left_cancel heq)
      refine ⟨fun hf => h0 ?_, Or.inl ⟨0, ?_⟩⟩
      · have := congrFun hf 0
        rwa [fold_zero, fold_zero] at this
      · intro j hj
        induction j using Fin.cases with
        | zero => exact absurd rfl hj
        | succ k => rw [fold_succ, fold_succ]; exact hrest k
    · have hk0 : i.val - 3 < n := by omega
      have hik : i = (⟨i.val - 3, hk0⟩ : Fin n).addNat 3 := by
        apply Fin.ext; simp; omega
      have e0 : t 0 = s 0 := hall 0 (by intro h; rw [← h] at h3; simp at h3)
      have e1 : t 1 = s 1 := hall 1 (by intro h; rw [← h] at h3; simp at h3)
      have e2 : t 2 = s 2 := hall 2 (by intro h; rw [← h, Fin.val_two] at h3; omega)
      refine ⟨fun hf => hi ?_, Or.inl ⟨(⟨i.val - 3, hk0⟩ : Fin n).succ, ?_⟩⟩
      · have := congrFun hf (⟨i.val - 3, hk0⟩ : Fin n).succ
        rw [fold_succ, fold_succ, ← hik] at this
        exact this
      · intro j hj
        induction j using Fin.cases with
        | zero => rw [fold_zero, fold_zero, e0, e1, e2]
        | succ k =>
          rw [fold_succ, fold_succ]
          apply hall
          intro hk
          apply hj
          rw [hik] at hk
          have := congrArg Fin.val hk
          simp at this
          exact congrArg Fin.succ (Fin.ext this)
  · have hx1 : x ≠ 1 := by
      intro h1; apply hne; funext i; rw [hx i, h1, one_mul]
    have hfs : ∀ j, fold s j = x * fold t j := by
      intro j
      induction j using Fin.cases with
      | zero => rw [fold_zero, fold_zero, hx 0, hx 1, hx 2]; group
      | succ k => rw [fold_succ, fold_succ, hx]
    refine ⟨fun hf => hx1 ?_, Or.inr ⟨x, hfs⟩⟩
    have := hfs 0
    rw [← hf] at this
    exact mul_eq_right.mp this.symm

/-- Theorem 7.6: graph homomorphism `Γ_D(T, n+3) →g Γ_D(T, n+1)`. -/
def foldHom (T : Type) [Group T] (n : ℕ) : diagGraph T (n + 3) →g diagGraph T (n + 1) where
  toFun := fold
  map_rel' := by
    intro t s hadj
    rw [diagGraph, SimpleGraph.fromRel_adj] at hadj ⊢
    obtain ⟨hne, h | h⟩ := hadj
    · obtain ⟨h1, h2⟩ := fold_rel t s hne h
      exact ⟨h1, Or.inl h2⟩
    · obtain ⟨h1, h2⟩ := fold_rel s t hne.symm h
      exact ⟨h1.symm, Or.inr h2⟩

theorem colorable_fold (T : Type) [Group T] (n k : ℕ) (h : (diagGraph T (n + 1)).Colorable k) :
    (diagGraph T (n + 3)).Colorable k := by
  obtain ⟨C⟩ := h
  exact ⟨C.comp (foldHom T n)⟩

theorem colorable_even_of_four (T : Type) [Group T] (c : ℕ) (h4 : (diagGraph T 4).Colorable c) :
    ∀ m : ℕ, Even m → 4 ≤ m → (diagGraph T m).Colorable c := by
  intro m ⟨r, hr⟩ h4m
  have hk : ∀ k : ℕ, (diagGraph T (2 * k + 4)).Colorable c := by
    intro k
    induction k with
    | zero => exact h4
    | succ k ih =>
      have e : 2 * (k + 1) + 4 = (2 * k + 3) + 3 := by ring
      rw [e]
      exact colorable_fold T (2 * k + 3) c ih
  have em : m = 2 * (r - 2) + 4 := by omega
  rw [em]
  exact hk (r - 2)

theorem colorable_even_of_two (T : Type) [Group T] (c : ℕ) (h2 : (diagGraph T 2).Colorable c) :
    ∀ m : ℕ, Even m → 2 ≤ m → (diagGraph T m).Colorable c := by
  intro m ⟨r, hr⟩ h2m
  have hk : ∀ k : ℕ, (diagGraph T (2 * k + 2)).Colorable c := by
    intro k
    induction k with
    | zero => exact h2
    | succ k ih =>
      have e : 2 * (k + 1) + 2 = (2 * k + 1) + 3 := by ring
      rw [e]
      exact colorable_fold T (2 * k + 1) c ih
  have em : m = 2 * (r - 1) + 2 := by omega
  rw [em]
  exact hk (r - 1)

/-- Theorem 7.5(b): `χ(Γ_D(T, m)) ≤ χ(Γ_D(T, 2))` for every group `T` and even `m ≥ 2`. -/
theorem chromaticNumber_le_two_of_even (T : Type) [Group T] (m : ℕ) (hm : Even m) (h2 : 2 ≤ m) :
    (diagGraph T m).chromaticNumber ≤ (diagGraph T 2).chromaticNumber :=
  SimpleGraph.chromaticNumber_le_of_forall_imp (fun c hc => colorable_even_of_two T c hc m hm h2)

/-- Theorem 7.5(a) (odd `m`): `Γ_D(T, m)` is `|T|`-colourable for every odd `m`. -/
theorem colorable_odd (T : Type) [Group T] [Fintype T] {m : ℕ} (hm : Odd m) :
    (diagGraph T m).Colorable (Fintype.card T) := by
  have h1 : (diagGraph T 1).Colorable (Fintype.card T) := by
    let ev := Fintype.equivFin T
    refine ⟨SimpleGraph.Coloring.mk (fun t => ev (t 0)) (fun {t s} hadj h => ?_)⟩
    apply hadj.ne
    funext i
    rw [Fin.eq_zero i]
    exact ev.injective h
  obtain ⟨k, rfl⟩ := hm
  induction k with
  | zero => exact h1
  | succ k ih =>
    have e : 2 * (k + 1) + 1 = (2 * k) + 3 := by ring
    rw [e]
    exact colorable_fold T (2 * k) (Fintype.card T) ih

/-- Theorem 7.5(a) (odd `m`): `χ(Γ_D(T, m)) = |T|` for every finite group `T` and odd `m`. -/
theorem chromaticNumber_odd (T : Type) [Group T] [Fintype T] {m : ℕ} (hm : Odd m) :
    (diagGraph T m).chromaticNumber = Fintype.card T := by
  have hm1 : 1 ≤ m := by obtain ⟨k, rfl⟩ := hm; omega
  exact le_antisymm (colorable_odd T hm).chromaticNumber_le (card_le_chromaticNumber T hm1)

/-- Paige's theorem (forward): a complete mapping gives a `|T|`-colouring of `Γ_D(T, 2)`. -/
private lemma completeMapping_rel_ne {T : Type} [Group T] {φ : T → T}
    (hφ : Function.Bijective φ) (hψ : Function.Bijective fun x => x * φ x)
    {t s : Fin 2 → T} (hne : t ≠ s)
    (hr : (∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : T, ∀ i, s i = x * t i)) :
    (t 0)⁻¹ * (t 1 * φ (t 1)) ≠ (s 0)⁻¹ * (s 1 * φ (s 1)) := by
  rcases hr with ⟨i, hi⟩ | ⟨x, hx⟩
  · have hti : t i ≠ s i := by
      intro heq; apply hne; funext j
      by_cases hj : j = i
      · rw [hj]; exact heq
      · exact hi j hj
    fin_cases i
    · rw [hi 1 (by decide)]
      exact fun heq => hti (inv_inj.mp (mul_right_cancel heq))
    · rw [hi 0 (by decide)]
      exact fun heq => hti (hψ.injective (mul_left_cancel heq))
  · have hx1 : x ≠ 1 := by
      intro hx1; apply hne; funext j; simp [hx j, hx1]
    intro heq
    have hcalc : (s 0)⁻¹ * (s 1 * φ (s 1)) = (t 0)⁻¹ * (t 1 * φ (x * t 1)) := by
      simp [hx 0, hx 1, mul_inv_rev, mul_assoc]
    rw [hcalc] at heq
    have hφeq : φ (t 1) = φ (x * t 1) := mul_left_cancel (mul_left_cancel heq)
    have hxt : 1 * t 1 = x * t 1 := by rw [one_mul]; exact hφ.injective hφeq
    exact hx1 (mul_right_cancel hxt).symm

/-- **Paige's Equivalence:** a finite group `T` has a complete mapping iff `Γ_D(T, 2)` is `|T|`-colourable. -/
theorem hasCompleteMapping_iff_colorable_two (T : Type) [Group T] [Fintype T] :
    HasCompleteMapping T ↔ (diagGraph T 2).Colorable (Fintype.card T) := by
  constructor
  · rintro ⟨φ, hφ, hψ⟩
    let C : (diagGraph T 2).Coloring T :=
      SimpleGraph.Coloring.mk (fun t => (t 0)⁻¹ * (t 1 * φ (t 1))) (by
        intro t s hadj
        rw [diagGraph, SimpleGraph.fromRel_adj] at hadj
        rcases hadj with ⟨hne, hr | hr⟩
        · exact completeMapping_rel_ne hφ hψ hne hr
        · exact (completeMapping_rel_ne hφ hψ hne.symm hr).symm)
    exact C.colorable
  · rintro ⟨C⟩
    let c0 : Fin (Fintype.card T) := C (fun _ => 1)
    let pt (a b : T) : Fin 2 → T := Fin.cons a (fun _ => b)
    have hrow_bij : ∀ a : T, Function.Bijective (fun b : T => C (pt a b)) := by
      intro a
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun b b' hbb' => ?_, (Fintype.card_fin _).symm⟩
      by_contra hne
      have hpne : pt a b ≠ pt a b' := fun h => hne (by simpa [pt] using congrFun h 1)
      have hadj : (diagGraph T 2).Adj (pt a b) (pt a b') := by
        refine adj_of_rel hpne (Or.inl ⟨1, fun j hj => ?_⟩)
        fin_cases j
        · rfl
        · exact absurd rfl hj
      exact C.valid hadj hbb'
    let ψ : T → T := fun a => Classical.choose ((hrow_bij a).2 c0)
    have hψ_c : ∀ a : T, C (pt a (ψ a)) = c0 := fun a => Classical.choose_spec ((hrow_bij a).2 c0)
    have hnot_adj : ∀ {a a' : T}, a ≠ a' → ¬ (diagGraph T 2).Adj (pt a (ψ a)) (pt a' (ψ a')) := by
      intro a a' _ hadj
      exact C.valid hadj ((hψ_c a).trans (hψ_c a').symm)
    have hψ_inj : Function.Injective ψ := by
      intro a a' heq
      by_contra hne
      have hpne : pt a (ψ a) ≠ pt a' (ψ a') := fun h => hne (by simpa [pt] using congrFun h 0)
      apply hnot_adj hne
      refine adj_of_rel hpne (Or.inl ⟨0, fun j hj => ?_⟩)
      fin_cases j
      · exact absurd rfl hj
      · simpa [pt] using heq
    have hdiag_inj : Function.Injective (fun a : T => a⁻¹ * ψ a) := by
      intro a a' heq
      have heq' : a⁻¹ * ψ a = (a')⁻¹ * ψ a' := heq
      by_contra hne
      have hpne : pt a (ψ a) ≠ pt a' (ψ a') := fun h => hne (by simpa [pt] using congrFun h 0)
      apply hnot_adj hne
      refine adj_of_rel hpne (Or.inr ⟨a' * a⁻¹, fun i => ?_⟩)
      fin_cases i
      · show a' = a' * a⁻¹ * a
        rw [mul_assoc, inv_mul_cancel, mul_one]
      · show ψ a' = a' * a⁻¹ * ψ a
        rw [mul_assoc, heq', mul_inv_cancel_left]
    have hψ_bij : Function.Bijective ψ :=
      (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, rfl⟩
    have hinv_bij : Function.Bijective (fun u : T => u⁻¹) := inv_bijective
    refine ⟨fun u => ψ u⁻¹, hψ_bij.comp hinv_bij, ?_⟩
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u u' heq => ?_, rfl⟩
    have heq' : (u⁻¹)⁻¹ * ψ u⁻¹ = ((u'⁻¹)⁻¹) * ψ u'⁻¹ := by simpa [inv_inv] using heq
    exact inv_injective (hdiag_inj heq')

theorem hasCompleteMapping_iff_chromaticNumber_two (T : Type) [Group T] [Fintype T] :
    HasCompleteMapping T ↔ (diagGraph T 2).chromaticNumber = Fintype.card T := by
  rw [hasCompleteMapping_iff_colorable_two]
  constructor
  · intro hcol
    exact le_antisymm hcol.chromaticNumber_le (card_le_chromaticNumber T (by omega))
  · intro heq
    exact SimpleGraph.chromaticNumber_le_iff_colorable.mp (le_of_eq heq)

theorem chromaticNumber_of_hasCompleteMapping (T : Type) [Group T] [Fintype T]
    (hcm : HasCompleteMapping T) {m : ℕ} (hm : 2 ≤ m) :
    (diagGraph T m).chromaticNumber = Fintype.card T := by
  rcases Nat.even_or_odd m with heven | hodd
  · have h2 := (hasCompleteMapping_iff_colorable_two T).mp hcm
    have hmcol := colorable_even_of_two T (Fintype.card T) h2 m heven hm
    exact le_antisymm hmcol.chromaticNumber_le (card_le_chromaticNumber T (by omega))
  · exact chromaticNumber_odd T hodd

/-- Every finite group of odd order has a complete mapping (`φ = id`). -/
theorem hasCompleteMapping_of_odd_card (T : Type) [Group T] [Fintype T]
    (hodd : Odd (Fintype.card T)) : HasCompleteMapping T := by
  obtain ⟨k, hk⟩ := hodd
  refine ⟨id, Function.bijective_id, ?_⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨Function.LeftInverse.injective (g := fun y : T => y ^ (k + 1)) (fun x => ?_), rfl⟩
  dsimp only [id]
  rw [← sq, ← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ, ← hk,
    pow_card_eq_one, one_mul]

theorem chromaticNumber_of_odd_card (T : Type) [Group T] [Fintype T]
    (hodd : Odd (Fintype.card T)) {m : ℕ} (hm : 1 ≤ m) :
    (diagGraph T m).chromaticNumber = Fintype.card T := by
  rcases Nat.even_or_odd m with heven | hm_odd
  · have hm2 : 2 ≤ m := by obtain ⟨r, rfl⟩ := heven; omega
    exact chromaticNumber_of_hasCompleteMapping T (hasCompleteMapping_of_odd_card T hodd) hm2
  · exact chromaticNumber_odd T hm_odd

/-- **Proposition 2.2 (Normal-Subgroup Submultiplicativity):** for any group `T` and `K ◁ T`,
`Colorable a` on `T ⧸ K` and `Colorable b` on `K` give `Colorable (a * b)` on `T`. -/
theorem colorable_mul_of_normal (T : Type) [Group T] (K : Subgroup T) [K.Normal] (m a b : ℕ)
    (hQ : (diagGraph (T ⧸ K) m).Colorable a) (hK : (diagGraph K m).Colorable b) :
    (diagGraph T m).Colorable (a * b) := by
  classical
  obtain ⟨CQ⟩ := hQ
  obtain ⟨CK⟩ := hK
  let π : T →* T ⧸ K := QuotientGroup.mk' K
  let sec : T ⧸ K → T := Function.surjInv QuotientGroup.mk_surjective
  have hsec : ∀ q : T ⧸ K, π (sec q) = q := Function.surjInv_eq QuotientGroup.mk_surjective
  have hmem : ∀ x : T, x * (sec (π x))⁻¹ ∈ K := by
    intro x
    rw [← QuotientGroup.eq_one_iff]
    change π (x * (sec (π x))⁻¹) = 1
    rw [map_mul, map_inv, hsec, mul_inv_cancel]
  let κ : T → K := fun x => ⟨x * (sec (π x))⁻¹, hmem x⟩
  let col : (Fin m → T) → Fin (a * b) := fun t =>
    finProdFinEquiv (CQ (fun j => π (t j)), CK (fun j => κ (t j)))
  have hrel : ∀ {t s : Fin m → T}, t ≠ s →
      ((∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : T, ∀ i, s i = x * t i)) → col t ≠ col s := by
    intro t s hne hr hc
    have hpair := finProdFinEquiv.injective hc
    have hcQ : CQ (fun j => π (t j)) = CQ (fun j => π (s j)) := congrArg Prod.fst hpair
    have hcK : CK (fun j => κ (t j)) = CK (fun j => κ (s j)) := congrArg Prod.snd hpair
    rcases hr with ⟨i, hi⟩ | ⟨x, hx⟩
    · have hti : t i ≠ s i := by
        intro heq; apply hne; funext j
        by_cases hj : j = i
        · rw [hj]; exact heq
        · exact hi j hj
      by_cases hπi : π (t i) = π (s i)
      · have hκne : (fun j => κ (t j)) ≠ (fun j => κ (s j)) := by
          intro hκeq
          have hval : (κ (t i)).1 = (κ (s i)).1 := congrArg Subtype.val (congrFun hκeq i)
          dsimp only [κ] at hval
          rw [hπi] at hval
          exact hti (mul_right_cancel hval)
        have hκadj : (diagGraph K m).Adj (fun j => κ (t j)) (fun j => κ (s j)) :=
          adj_of_rel hκne (Or.inl ⟨i, fun j hj => by rw [hi j hj]⟩)
        exact CK.valid hκadj hcK
      · have hπne : (fun j => π (t j)) ≠ (fun j => π (s j)) := fun h => hπi (congrFun h i)
        have hπadj : (diagGraph (T ⧸ K) m).Adj (fun j => π (t j)) (fun j => π (s j)) :=
          adj_of_rel hπne (Or.inl ⟨i, fun j hj => by rw [hi j hj]⟩)
        exact CQ.valid hπadj hcQ
    · obtain ⟨j0, hj0⟩ : ∃ j0 : Fin m, t j0 ≠ s j0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      have hx1 : x ≠ 1 := by
        intro hx1; exact hj0 (by rw [hx j0, hx1, one_mul])
      by_cases hπx : π x = 1
      · have hxK : x ∈ K := (QuotientGroup.eq_one_iff x).mp hπx
        have hκmul : ∀ j : Fin m, κ (s j) = (⟨x, hxK⟩ : K) * κ (t j) := by
          intro j
          ext
          change s j * (sec (π (s j)))⁻¹ = x * (t j * (sec (π (t j)))⁻¹)
          have hπsj : π (s j) = π (t j) := by rw [hx j, map_mul, hπx, one_mul]
          rw [hπsj, hx j, mul_assoc]
        have hκne : (fun j => κ (t j)) ≠ (fun j => κ (s j)) := by
          intro hκeq
          have h0 := congrArg Subtype.val (congrFun hκeq j0)
          rw [hκmul j0] at h0
          change t j0 * (sec (π (t j0)))⁻¹ = x * (t j0 * (sec (π (t j0)))⁻¹) at h0
          have h1 : 1 * (t j0 * (sec (π (t j0)))⁻¹) = x * (t j0 * (sec (π (t j0)))⁻¹) := by
            rw [one_mul]; exact h0
          exact hx1 (mul_right_cancel h1).symm
        have hκadj : (diagGraph K m).Adj (fun j => κ (t j)) (fun j => κ (s j)) :=
          adj_of_rel hκne (Or.inr ⟨⟨x, hxK⟩, hκmul⟩)
        exact CK.valid hκadj hcK
      · have hπne : (fun j => π (t j)) ≠ (fun j => π (s j)) := by
          intro hπeq
          have h0 : π (t j0) = π (s j0) := congrFun hπeq j0
          rw [hx j0, map_mul] at h0
          have h1 : 1 * π (t j0) = π x * π (t j0) := by rw [one_mul]; exact h0
          exact hπx (mul_right_cancel h1).symm
        have hπadj : (diagGraph (T ⧸ K) m).Adj (fun j => π (t j)) (fun j => π (s j)) :=
          adj_of_rel hπne (Or.inr ⟨π x, fun j => by rw [hx j, map_mul]⟩)
        exact CQ.valid hπadj hcQ
  refine ⟨SimpleGraph.Coloring.mk col (fun {t s} hadj => ?_)⟩
  rw [diagGraph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj with ⟨hne, hr | hr⟩
  · exact hrel hne hr
  · exact (hrel hne.symm hr).symm

/-- Isomorphic groups have isomorphic diagonal graphs and identical chromatic colourability. -/
theorem colorable_of_mulEquiv {T₁ T₂ : Type} [Group T₁] [Group T₂] (e : T₁ ≃* T₂) (m c : ℕ)
    (h : (diagGraph T₂ m).Colorable c) : (diagGraph T₁ m).Colorable c := by
  obtain ⟨C⟩ := h
  let hom : diagGraph T₁ m →g diagGraph T₂ m := {
    toFun := fun t i => e (t i)
    map_rel' := by
      intro t s hadj
      rw [diagGraph, SimpleGraph.fromRel_adj] at hadj ⊢
      have hne' : (fun i => e (t i)) ≠ (fun i => e (s i)) := by
        intro heq; apply hadj.1; funext i; exact e.injective (congrFun heq i)
      refine ⟨hne', ?_⟩
      rcases hadj.2 with (⟨i, hi⟩ | ⟨x, hx⟩) | (⟨i, hi⟩ | ⟨x, hx⟩)
      · exact Or.inl (Or.inl ⟨i, fun j hj => by dsimp only; rw [hi j hj]⟩)
      · exact Or.inl (Or.inr ⟨e x, fun i => by dsimp only; rw [hx i, map_mul]⟩)
      · exact Or.inr (Or.inl ⟨i, fun j hj => by dsimp only; rw [hi j hj]⟩)
      · exact Or.inr (Or.inr ⟨e x, fun i => by dsimp only; rw [hx i, map_mul]⟩)
  }
  exact ⟨C.comp hom⟩

/-! ## Part II: General Obstruction Laws (`m = 2` & All Groups of Order `2 mod 4`) -/

/-- Any finite group `T` admitting a homomorphism `φ : T →* A` (`CommGroup A`) with `∏ x, φ x ≠ 1`
has no complete mapping. -/
theorem no_completeMapping_of_prod_hom_ne_one {T A : Type} [Group T] [Fintype T] [CommGroup A]
    (φ : T →* A) (hprod : (∏ x : T, φ x) ≠ 1) : ¬ HasCompleteMapping T := by
  rintro ⟨f, hf, hψ⟩
  have h1 : ∏ x : T, φ (x * f x) = ∏ x : T, φ x := hψ.prod_comp (fun y => φ y)
  have h2 : ∏ x : T, φ (f x) = ∏ x : T, φ x := hf.prod_comp (fun y => φ y)
  simp only [map_mul, Finset.prod_mul_distrib] at h1
  rw [h2] at h1
  exact hprod (mul_eq_left.mp h1)

/-- Any finite group `T` admitting `φ : T →* A` (`CommGroup A`) with `∏ x, φ x ≠ 1` satisfies
`¬ (diagGraph T 2).Colorable (|T| + 1)`, hence `|T| + 2 ≤ χ(Γ_D(T, 2))`. -/
theorem not_colorable_card_add_one_m2_of_prod_hom_ne_one {T A : Type} [Group T] [Fintype T]
    [CommGroup A] (φ : T →* A) (hprod : (∏ x : T, φ x) ≠ 1) :
    ¬ (diagGraph T 2).Colorable (Fintype.card T + 1) := by
  classical
  rintro ⟨C⟩
  let n := Fintype.card T
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard : Fintype.card (Fin (n + 1)) * (n - 1) < Fintype.card (Fin 2 → T) := by
    simp only [Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    obtain ⟨d, hd⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    change (n + 1) * (n - 1) < n ^ 2
    rw [hd]
    have : (d + 1 + 1) * d < (d + 1) ^ 2 := by nlinarith
    simpa using this
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun t => C t) hcard
  let S : Finset (Fin 2 → T) := Finset.univ.filter (fun t => C t = c)
  have hS : n ≤ S.card := by change n - 1 < S.card at hc; omega
  have hind : ∀ t ∈ S, ∀ s ∈ S, t ≠ s → ¬ (diagGraph T 2).Adj t s := by
    intro t ht s hs _ hadj
    exact C.valid hadj (((Finset.mem_filter.mp ht).2).trans ((Finset.mem_filter.mp hs).2).symm)
  have hfull : ∀ (f : (Fin 2 → T) → T), Set.InjOn f S → ∏ t ∈ S, φ (f t) = ∏ x : T, φ x := by
    intro f hf
    have himg : S.image f = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hle := Finset.card_le_univ (S.image f)
      rw [Finset.card_image_of_injOn hf] at hle ⊢
      change S.card ≤ n at hle
      change S.card = n
      omega
    rw [← himg, Finset.prod_image hf]
  have inj0 : Set.InjOn (fun t : Fin 2 → T => t 0) S := by
    intro t ht s hs h
    by_contra hne
    refine hind t ht s hs hne (adj_of_rel hne (Or.inl ⟨1, fun j hj => ?_⟩))
    fin_cases j
    · exact h
    · exact absurd rfl hj
  have inj1 : Set.InjOn (fun t : Fin 2 → T => t 1) S := by
    intro t ht s hs h
    by_contra hne
    refine hind t ht s hs hne (adj_of_rel hne (Or.inl ⟨0, fun j hj => ?_⟩))
    fin_cases j
    · exact absurd rfl hj
    · exact h
  have inj2 : Set.InjOn (fun t : Fin 2 → T => (t 0)⁻¹ * t 1) S := by
    intro t ht s hs h
    by_contra hne
    refine hind t ht s hs hne (adj_of_rel hne (Or.inr ⟨s 0 * (t 0)⁻¹, fun i => ?_⟩))
    have h' : (t 0)⁻¹ * t 1 = (s 0)⁻¹ * s 1 := h
    fin_cases i
    · simp
    · show s 1 = s 0 * (t 0)⁻¹ * t 1
      rw [mul_assoc, h', mul_inv_cancel_left]
  have p0 := hfull _ inj0
  have p1 := hfull _ inj1
  have p2 := hfull _ inj2
  simp only [map_mul, map_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib] at p2
  rw [p0, p1, inv_mul_cancel] at p2
  exact hprod p2.symm

/-- Cayley's left-regular sign lemma: if `|G| = 2^a * k` (`a ≥ 1`, `Odd k`) and `orderOf g = 2^a`,
then left multiplication by `g` is an odd permutation of `G`. -/
theorem sign_leftMul_eq_neg_one {G : Type} [Group G] [Fintype G] [DecidableEq G] {a k : ℕ}
    (ha : 1 ≤ a) (hk : Odd k) (hcard : Fintype.card G = 2 ^ a * k)
    {g : G} (hg : orderOf g = 2 ^ a) :
    Equiv.Perm.sign (MulAction.toPermHom G G g) = -1 := by
  let σ : Equiv.Perm G := MulAction.toPermHom G G g
  have hσ_pow : σ ^ (2 ^ a) = 1 := by
    change (MulAction.toPermHom G G g) ^ (2 ^ a) = 1
    rw [← map_pow, ← hg, pow_orderOf_eq_one, map_one]
  have hg_ne_one : g ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hg
    have hgt : 1 < 2 ^ a := Nat.one_lt_pow (by omega) (by norm_num)
    omega
  have hfp : Fintype.card (Function.fixedPoints σ) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨x, hx⟩ => ?_⟩
    have hgx : g * x = 1 * x := by
      rw [one_mul]
      exact hx
    exact hg_ne_one (mul_right_cancel hgx)
  have hct : σ.cycleType = Multiset.replicate σ.cycleType.card (2 ^ a) := by
    rw [Multiset.eq_replicate_card]
    intro n hn
    apply Nat.dvd_antisymm
    · exact (Equiv.Perm.dvd_of_mem_cycleType hn).trans (orderOf_dvd_of_pow_eq_one hσ_pow)
    · have hn2 : 2 ≤ n := Equiv.Perm.two_le_of_mem_cycleType hn
      obtain ⟨c, τ, hστ, hdisj, hcyc, hncard⟩ := Equiv.Perm.mem_cycleType_iff.mp hn
      obtain ⟨x, hx⟩ : c.support.Nonempty := Finset.card_pos.mp (by omega)
      have hτx : τ x = x := (hdisj x).resolve_left (Equiv.Perm.mem_support.mp hx)
      have hτpow : ∀ r : ℕ, (τ ^ r) x = x := by
        intro r
        induction r with
        | zero => rfl
        | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hτx]
      have hσnx : (σ ^ n) x = x := by
        rw [hστ, hdisj.commute.mul_pow, Equiv.Perm.mul_apply, hτpow n, ← hncard, ← hcyc.orderOf,
          pow_orderOf_eq_one]
        rfl
      have hgnx : g ^ n * x = 1 * x := by
        rw [one_mul]
        have : ((MulAction.toPermHom G G (g ^ n)) : Equiv.Perm G) x = x := by
          rwa [map_pow]
        exact this
      have hgn1 : g ^ n = 1 := mul_right_cancel hgnx
      rw [← hg]
      exact orderOf_dvd_of_pow_eq_one hgn1
  have hpos : 0 < 2 ^ a := by positivity
  have hnotodd : ¬ Odd (2 ^ a) := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [pow_succ', Nat.not_odd_iff_even]
    exact even_two_mul _
  have hsgn := Equiv.Perm.sign_of_cycleType_eq_replicate hpos hct
  rw [if_neg hnotodd, hfp, hcard, Nat.sub_zero, Nat.mul_div_cancel_left _ hpos, hk.neg_one_pow] at hsgn
  exact hsgn

/-- Explicit bijection `(ker ψ) × Bool ≃ G` whenever `ψ : G →* ℤˣ` satisfies `ψ g = -1`. -/
private noncomputable def kerBoolEquiv {G : Type} [Group G] (ψ : G →* ℤˣ) (g : G) (hg : ψ g = -1) :
    ψ.ker × Bool ≃ G :=
  Equiv.ofBijective
    (fun p => if p.2 then g * p.1.1 else p.1.1)
    ⟨by
      rintro ⟨⟨h1, hh1⟩, b1⟩ ⟨⟨h2, hh2⟩, b2⟩ heq
      cases b1 <;> cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq
        exact Prod.ext (Subtype.ext heq) rfl
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq
        have hψ := congrArg ψ heq
        rw [MonoidHom.mem_ker.mp hh1, map_mul, hg, MonoidHom.mem_ker.mp hh2] at hψ
        exact absurd hψ (by decide)
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq
        have hψ := congrArg ψ heq
        rw [MonoidHom.mem_ker.mp hh2, map_mul, hg, MonoidHom.mem_ker.mp hh1] at hψ
        exact absurd hψ (by decide)
      · simp only [↓reduceIte] at heq
        exact Prod.ext (Subtype.ext (mul_left_cancel heq)) rfl,
     by
      intro x
      rcases Int.units_eq_one_or (ψ x) with hx1 | hx1
      · exact ⟨(⟨x, MonoidHom.mem_ker.mpr hx1⟩, false), rfl⟩
      · have hmem : g⁻¹ * x ∈ ψ.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hg, hx1]
          decide
        refine ⟨(⟨g⁻¹ * x, hmem⟩, true), ?_⟩
        simp⟩

private lemma kerBoolEquiv_apply {G : Type} [Group G] (ψ : G →* ℤˣ) (g : G) (hg : ψ g = -1)
    (p : ψ.ker × Bool) : kerBoolEquiv ψ g hg p = if p.2 then g * p.1.1 else p.1.1 := rfl

/-- Unconditional `m = 2` lower bound for **every** finite group `T` of order `2k` (`k` odd):
`¬ HasCompleteMapping T` and `|T| + 2 ≤ χ(Γ_D(T, 2))`. -/
theorem card_add_two_le_chromaticNumber_m2_of_two_mul_odd (T : Type) [Group T] [Fintype T]
    {k : ℕ} (hk : Odd k) (hcard : Fintype.card T = 2 * k) :
    ¬ HasCompleteMapping T ∧ (Fintype.card T + 2 : ℕ∞) ≤ (diagGraph T 2).chromaticNumber := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card 2 (by rw [hcard]; exact dvd_mul_right 2 k)
  let ψ : T →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom T T)
  have hψz : ψ z = -1 :=
    sign_leftMul_eq_neg_one (a := 1) (by omega) hk (by simpa using hcard) (by simpa using hz)
  let eqv := kerBoolEquiv ψ z hψz
  have hcard_eqv : Fintype.card (ψ.ker × Bool) = Fintype.card T := Fintype.card_congr eqv
  rw [Fintype.card_prod, Fintype.card_bool, hcard] at hcard_eqv
  have hker_card : Fintype.card ψ.ker = k := by omega
  have hprod_neg : (∏ x : T, ψ x) = -1 := by
    rw [← eqv.prod_comp (fun x => ψ x), Fintype.prod_prod_type]
    have hinner : ∀ h : ψ.ker, (∏ b : Bool, ψ (eqv (h, b))) = -1 := by
      intro h
      rw [Fintype.prod_bool]
      dsimp only [eqv]
      rw [kerBoolEquiv_apply, kerBoolEquiv_apply]
      simp [map_mul, hψz, MonoidHom.mem_ker.mp h.2]
    simp only [hinner, Finset.prod_const, Finset.card_univ, hker_card, hk.neg_one_pow]
  have hprod_ne : (∏ x : T, ψ x) ≠ 1 := by rw [hprod_neg]; decide
  refine ⟨no_completeMapping_of_prod_hom_ne_one ψ hprod_ne, ?_⟩
  have hnot := not_colorable_card_add_one_m2_of_prod_hom_ne_one ψ hprod_ne
  have hlt : ((Fintype.card T + 1 : ℕ) : ℕ∞) < (diagGraph T 2).chromaticNumber :=
    not_le.mp (fun hle => hnot (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle))
  exact Order.add_one_le_of_lt hlt

/-- Double-counting helpers & Order 2 (mod 4) Lower Bound: for every finite group `T` of order `2k` (`k` odd)
and every even `m > 0`, `¬ (diagGraph T m).Colorable |T|`. -/
private lemma adj_update {T : Type} [Group T] {m : ℕ} (t : Fin m → T) (i : Fin m) (x y : T)
    (hxy : x ≠ y) : (diagGraph T m).Adj (Function.update t i x) (Function.update t i y) :=
  adj_of_rel (fun h => hxy (by simpa using congrFun h i))
    (Or.inl ⟨i, fun j hj => by rw [Function.update_of_ne hj, Function.update_of_ne hj]⟩)

private lemma adj_smul {T : Type} [Group T] {m : ℕ} (t : Fin m → T) (hm : 0 < m) (x y : T)
    (hxy : x ≠ y) : (diagGraph T m).Adj (fun j => x * t j) (fun j => y * t j) :=
  adj_of_rel (fun h => hxy (mul_right_cancel (congrFun h ⟨0, hm⟩)))
    (Or.inr ⟨y * x⁻¹, fun _ => by simp [mul_assoc]⟩)

private lemma line_sum {T : Type} [Group T] [Fintype T] {m : ℕ}
    (C : (diagGraph T m).Coloring (Fin (Fintype.card T))) (c0 : Fin (Fintype.card T))
    (L : T → (Fin m → T)) (hL : ∀ x y, x ≠ y → (diagGraph T m).Adj (L x) (L y)) :
    ∑ x : T, (if C (L x) = c0 then (1 : ℤ) else 0) = 1 := by
  have hinj : Function.Injective (fun x => C (L x)) := fun x y hxy => by
    by_contra hne; exact C.valid (hL x y hne) hxy
  have hbij : Function.Bijective (fun x => C (L x)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩
  rw [hbij.sum_comp (fun y => if y = c0 then (1 : ℤ) else 0)]
  simp

private lemma dc_update {T : Type} [Group T] [Fintype T] {m : ℕ}
    (ind g : (Fin m → T) → ℤ) (i : Fin m)
    (hind : ∀ t : Fin m → T, ∑ x : T, ind (Function.update t i x) = 1)
    (hg : ∀ (t : Fin m → T) (x : T), g (Function.update t i x) = g t) :
    (Fintype.card T : ℤ) * ∑ t, ind t * g t = ∑ t, g t := by
  have he : Function.Involutive (fun p : (Fin m → T) × T => (Function.update p.1 i p.2, p.1 i)) :=
    fun p => by simp
  have h1 := Equiv.sum_comp he.toPerm (fun p : (Fin m → T) × T => ind p.1 * g p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  simp only [Function.Involutive.coe_toPerm, hg] at h1
  have h2 : ∀ t : Fin m → T, ∑ x : T, ind (Function.update t i x) * g t = g t := fun t => by
    rw [← Finset.sum_mul, hind, one_mul]
  simp only [h2] at h1
  rw [h1]; simp [Finset.mul_sum]

private lemma dc_smul {T : Type} [Group T] [Fintype T] {m : ℕ}
    (ind g : (Fin m → T) → ℤ)
    (hind : ∀ t : Fin m → T, ∑ x : T, ind (fun j => x * t j) = 1)
    (hg : ∀ (t : Fin m → T) (x : T), g (fun j => x * t j) = g t) :
    (Fintype.card T : ℤ) * ∑ t, ind t * g t = ∑ t, g t := by
  have he : Function.Involutive (fun p : (Fin m → T) × T => ((fun j => p.2 * p.1 j), p.2⁻¹)) :=
    fun p => by simp
  have h1 := Equiv.sum_comp he.toPerm (fun p : (Fin m → T) × T => ind p.1 * g p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  simp only [Function.Involutive.coe_toPerm, hg] at h1
  have h2 : ∀ t : Fin m → T, ∑ x : T, ind (fun j => x * t j) * g t = g t := fun t => by
    rw [← Finset.sum_mul, hind, one_mul]
  simp only [h2] at h1
  rw [h1]; simp [Finset.mul_sum]

theorem not_colorable_card_of_two_mul_odd (T : Type) [Group T] [Fintype T] {m : ℕ}
    (k : ℕ) (hk : Odd k) (hcard : Fintype.card T = 2 * k) (hm : Even m) (hm0 : 0 < m) :
    ¬ (diagGraph T m).Colorable (Fintype.card T) := by
  classical
  rintro ⟨C⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card 2 (by rw [hcard]; exact dvd_mul_right 2 k)
  let φ : T →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom T T)
  have hφz : φ z = -1 :=
    sign_leftMul_eq_neg_one (a := 1) (by omega) hk (by simpa using hcard) (by simpa using hz)
  let e : T → ℤ := fun x => ((φ x : ℤˣ) : ℤ)
  have he_mul : ∀ x y, e (x * y) = e x * e y := fun x y => by simp [e, map_mul]
  have he_sq : ∀ x, e x = 1 ∨ e x = -1 := fun x => by
    rcases Int.units_eq_one_or (φ x) with h | h
    · left; simp [e, h]
    · right; simp [e, h]
  have he_sum : ∑ x : T, e x = 0 := by
    have h : ∑ x : T, e (z * x) = ∑ x : T, e x := Equiv.sum_comp (Equiv.mulLeft z) e
    simp only [e, map_mul, hφz, Units.val_neg, neg_mul, one_mul, Finset.sum_neg_distrib] at h
    linarith
  have hn : 0 < Fintype.card T := by rw [hcard]; obtain ⟨r, hr⟩ := hk; omega
  have hnZ : (Fintype.card T : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨ind, hind⟩ : ∃ ind : (Fin m → T) → ℤ,
      ∀ t, ind t = if C t = (⟨0, hn⟩ : Fin (Fintype.card T)) then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hline_i : ∀ (i : Fin m) (t : Fin m → T), ∑ x : T, ind (Function.update t i x) = 1 := by
    intro i t; simp only [hind]; exact line_sum C _ _ (fun x y h => adj_update t i x y h)
  have hline_0 : ∀ t : Fin m → T, ∑ x : T, ind (fun j => x * t j) = 1 := by
    intro t; simp only [hind]; exact line_sum C _ _ (fun x y h => adj_smul t hm0 x y h)
  have hZ : ∀ u : Finset (Fin m), u.Nonempty → ∑ t : Fin m → T, ∏ j ∈ u, e (t j) = 0 := by
    rintro u ⟨j0, hj0⟩
    have h1 : ∀ t : Fin m → T, ∏ j ∈ u, e (t j) = ∏ j, (if j ∈ u then e (t j) else 1) := fun t => by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    simp only [h1]
    rw [← Fintype.prod_sum (fun (j : Fin m) (x : T) => if j ∈ u then e x else (1 : ℤ))]
    exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0, he_sum])
  have hW0 : ∀ u : Finset (Fin m), u.Nonempty → ∑ t, ind t * ∏ j ∈ u, e (t j) = 0 := by
    intro u hu
    have key : (Fintype.card T : ℤ) * ∑ t, ind t * ∏ j ∈ u, e (t j) = 0 := by
      by_cases huniv : u = Finset.univ
      · rw [dc_smul ind (fun t => ∏ j ∈ u, e (t j)) hline_0 ?_, hZ u hu]
        intro t x; subst huniv
        simp only [he_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hx : e x ^ m = 1 := by
          rcases he_sq x with h | h
          · rw [h, one_pow]
          · rw [h, hm.neg_one_pow]
        rw [hx, one_mul]
      · obtain ⟨i, hi⟩ : ∃ i, i ∉ u := by
          by_contra h; push Not at h; exact huniv (Finset.eq_univ_iff_forall.mpr h)
        rw [dc_update ind (fun t => ∏ j ∈ u, e (t j)) i (hline_i i) ?_, hZ u hu]
        intro t x
        exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)])
    exact (mul_eq_zero.mp key).resolve_left hnZ
  have hWe : (Fintype.card T : ℤ) * ∑ t, ind t = (Fintype.card T : ℤ) ^ m := by
    simpa using dc_update ind (fun _ => (1 : ℤ)) ⟨0, hm0⟩ (hline_i ⟨0, hm0⟩) (fun _ _ => rfl)
  have hsum : ∑ t, ind t * ∏ j, (1 + e (t j)) = ∑ t, ind t := by
    have h1 : ∀ t : Fin m → T, ind t * ∏ j, (1 + e (t j)) =
        ∑ u ∈ (Finset.univ : Finset (Fin m)).powerset, ind t * ∏ j ∈ u, e (t j) := fun t => by
      rw [Finset.prod_one_add, Finset.mul_sum]
    simp only [h1]
    rw [Finset.sum_comm, Finset.sum_eq_single (∅ : Finset (Fin m))]
    · simp
    · intro u _ hu; exact hW0 u (Finset.nonempty_iff_ne_empty.mpr hu)
    · intro h; exact absurd (Finset.empty_mem_powerset _) h
  have hdvd : (2 : ℤ) ^ m ∣ ∑ t, ind t := by
    rw [← hsum]
    refine Finset.dvd_sum (fun t _ => Dvd.dvd.mul_left ?_ _)
    rw [show (2 : ℤ) ^ m = ∏ _j : Fin m, (2 : ℤ) by simp]
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => ?_)
    rcases he_sq (t j) with h | h <;> (rw [h]; norm_num)
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, hcard] at hWe
  push_cast at hWe
  have h3 : (2 : ℤ) ^ m * (2 * (k : ℤ) * q) = 2 ^ m * (k : ℤ) ^ m := by rw [mul_pow] at hWe; linarith
  have h4 : 2 * (k : ℤ) * q = (k : ℤ) ^ m := mul_left_cancel₀ (pow_ne_zero m two_ne_zero) h3
  have hodd : Odd ((k : ℤ) ^ m) := (by exact_mod_cast hk : Odd (k : ℤ)).pow
  exact (Int.not_even_iff_odd.mpr hodd) ⟨(k : ℤ) * q, by rw [← h4]; ring⟩

/-! ## Part III: Main Dichotomy Target (`C₄`) & Complete Chromatic Sequences for `C₆` and `S₃` -/

abbrev C4 : Type := Multiplicative (ZMod 4)

def tblC4_4 : ℕ := 27999667615316816264247461632387067000582211886755242205811406463193990779284958403733301648761803138260380551532286462857289333986829917782588852960347374530865035329944487927240

def colC4_4 (a b c d : ZMod 4) : ℕ :=
  tblC4_4 / 5 ^ (64 * a.val + 16 * b.val + 4 * c.val + d.val) % 5

private lemma chk_c4_0 : ∀ a a' b c d : ZMod 4, a ≠ a' → colC4_4 a b c d ≠ colC4_4 a' b c d := by decide +kernel
private lemma chk_c4_1 : ∀ a b b' c d : ZMod 4, b ≠ b' → colC4_4 a b c d ≠ colC4_4 a b' c d := by decide +kernel
private lemma chk_c4_2 : ∀ a b c c' d : ZMod 4, c ≠ c' → colC4_4 a b c d ≠ colC4_4 a b c' d := by decide +kernel
private lemma chk_c4_3 : ∀ a b c d d' : ZMod 4, d ≠ d' → colC4_4 a b c d ≠ colC4_4 a b c d' := by decide +kernel
private lemma chk_c4_d : ∀ x a b c d : ZMod 4, x ≠ 0 →
    colC4_4 a b c d ≠ colC4_4 (x + a) (x + b) (x + c) (x + d) := by decide +kernel

theorem colorable_five_C4_m4 : (diagGraph C4 4).Colorable 5 := by
  let col : (Fin 4 → C4) → Fin 5 := fun t =>
    ⟨colC4_4 (Multiplicative.toAdd (t 0)) (Multiplicative.toAdd (t 1))
      (Multiplicative.toAdd (t 2)) (Multiplicative.toAdd (t 3)), Nat.mod_lt _ (by norm_num)⟩
  have hrel : ∀ {t s : Fin 4 → C4}, t ≠ s →
      ((∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : C4, ∀ i, s i = x * t i)) → col t ≠ col s := by
    intro t s hne hr hc
    have hv := congrArg Fin.val hc
    dsimp only [col] at hv
    rcases hr with ⟨i, hi⟩ | ⟨x, hx⟩
    · have hti : Multiplicative.toAdd (t i) ≠ Multiplicative.toAdd (s i) := fun h =>
        hne (funext fun j => if hj : j = i then hj ▸ Multiplicative.toAdd.injective h else hi j hj)
      fin_cases i
      · rw [hi 1 (by decide), hi 2 (by decide), hi 3 (by decide)] at hv; exact chk_c4_0 _ _ _ _ _ hti hv
      · rw [hi 0 (by decide), hi 2 (by decide), hi 3 (by decide)] at hv; exact chk_c4_1 _ _ _ _ _ hti hv
      · rw [hi 0 (by decide), hi 1 (by decide), hi 3 (by decide)] at hv; exact chk_c4_2 _ _ _ _ _ hti hv
      · rw [hi 0 (by decide), hi 1 (by decide), hi 2 (by decide)] at hv; exact chk_c4_3 _ _ _ _ _ hti hv
    · have hx0 : Multiplicative.toAdd x ≠ 0 := fun h =>
        have hx1 : x = 1 := Multiplicative.toAdd.injective (h.trans toAdd_one.symm)
        hne (funext fun j => by rw [hx j, hx1, one_mul])
      rw [hx 0, hx 1, hx 2, hx 3] at hv
      simp only [toAdd_mul] at hv
      exact chk_c4_d _ _ _ _ _ hx0 hv
  refine ⟨SimpleGraph.Coloring.mk col (fun {t s} hadj => ?_)⟩
  rw [diagGraph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj with ⟨hne, hr | hr⟩
  · exact hrel hne hr
  · exact (hrel hne.symm hr).symm

/-- Main dichotomy resolution (`Statement.lean`): strict improvement of the Theorem 7.5(b) bound. -/
theorem bound_not_always_attained : ¬ BoundAlwaysAttained := by
  intro h
  have hprod : (∏ x : C4, ( MonoidHom.id C4) x) ≠ 1 := by decide
  have hno := no_completeMapping_of_prod_hom_ne_one (MonoidHom.id C4) hprod
  have hnot5 : ¬ (diagGraph C4 2).Colorable 5 := by
    have hc : Fintype.card C4 + 1 = 5 := by decide
    rw [← hc]
    exact not_colorable_card_add_one_m2_of_prod_hom_ne_one (MonoidHom.id C4) hprod
  have heq := h C4 4 (by decide) (by norm_num) hno
  have hle : (diagGraph C4 4).chromaticNumber ≤ (5 : ℕ) := colorable_five_C4_m4.chromaticNumber_le
  rw [heq] at hle
  exact hnot5 (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle)

/-! ### Complete Chromatic Sequence for `C₆` (`m = 2, 3, 4, …`) -/

abbrev C6 : Type := Multiplicative (ZMod 6)

def tblC6_2 : ℕ := 91116792490336901362963084920456
def colC6_2 (a b : ZMod 6) : ℕ := tblC6_2 / 8 ^ (6 * a.val + b.val) % 8

private lemma chk_c6_2_0 : ∀ a a' b : ZMod 6, a ≠ a' → colC6_2 a b ≠ colC6_2 a' b := by decide +kernel
private lemma chk_c6_2_1 : ∀ a b b' : ZMod 6, b ≠ b' → colC6_2 a b ≠ colC6_2 a b' := by decide +kernel
private lemma chk_c6_2_d : ∀ x a b : ZMod 6, x ≠ 0 → colC6_2 a b ≠ colC6_2 (x + a) (x + b) := by decide +kernel

theorem colorable_eight_C6_m2 : (diagGraph C6 2).Colorable 8 := by
  let col : (Fin 2 → C6) → Fin 8 := fun t =>
    ⟨colC6_2 (Multiplicative.toAdd (t 0)) (Multiplicative.toAdd (t 1)), Nat.mod_lt _ (by norm_num)⟩
  have hrel : ∀ {t s : Fin 2 → C6}, t ≠ s →
      ((∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : C6, ∀ i, s i = x * t i)) → col t ≠ col s := by
    intro t s hne hr hc
    have hv := congrArg Fin.val hc; dsimp only [col] at hv
    rcases hr with ⟨i, hi⟩ | ⟨x, hx⟩
    · have hti : Multiplicative.toAdd (t i) ≠ Multiplicative.toAdd (s i) := fun h =>
        hne (funext fun j => if hj : j = i then hj ▸ Multiplicative.toAdd.injective h else hi j hj)
      fin_cases i
      · rw [hi 1 (by decide)] at hv; exact chk_c6_2_0 _ _ _ hti hv
      · rw [hi 0 (by decide)] at hv; exact chk_c6_2_1 _ _ _ hti hv
    · have hx0 : Multiplicative.toAdd x ≠ 0 := fun h =>
        have hx1 : x = 1 := Multiplicative.toAdd.injective (h.trans toAdd_one.symm)
        hne (funext fun j => by rw [hx j, hx1, one_mul])
      rw [hx 0, hx 1] at hv; simp only [toAdd_mul] at hv
      exact chk_c6_2_d _ _ _ hx0 hv
  refine ⟨SimpleGraph.Coloring.mk col (fun {t s} hadj => ?_)⟩
  rw [diagGraph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj with ⟨hne, hr | hr⟩
  · exact hrel hne hr
  · exact (hrel hne.symm hr).symm

theorem chromaticNumber_C6_m2 : (diagGraph C6 2).chromaticNumber = 8 := by
  have h2 := (card_add_two_le_chromaticNumber_m2_of_two_mul_odd C6 (k := 3) (by decide) (by decide)).2
  have hc : (Fintype.card C6 + 2 : ℕ∞) = 8 := by decide
  rw [hc] at h2
  exact le_antisymm colorable_eight_C6_m2.chromaticNumber_le h2

/-- 108-entry `K₁₂`-invariant proper 7-colouring of `Γ_D(C₆, 4)` via `(a+b+c, π₃(a+b), d)`. -/
def tblC6_4 : ℕ := 8328221566642765834967844866951492582838926180983562033262122874455723012613780068055645955

def colC6_Q (u0 : ZMod 6) (u1 : ZMod 3) (u2 : ZMod 6) : ℕ :=
  tblC6_4 / 7 ^ (18 * u0.val + 6 * u1.val + u2.val) % 7

private def pi3C6 : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)

private lemma chk_c6_4_01 : ∀ (u0 : ZMod 6) (u1 : ZMod 3) (u2 d : ZMod 6), d ≠ 0 →
    colC6_Q u0 u1 u2 ≠ colC6_Q (u0 + d) (u1 + pi3C6 d) u2 := by decide +kernel
private lemma chk_c6_4_2 : ∀ (u0 : ZMod 6) (u1 : ZMod 3) (u2 d : ZMod 6), d ≠ 0 →
    colC6_Q u0 u1 u2 ≠ colC6_Q (u0 + d) u1 u2 := by decide +kernel
private lemma chk_c6_4_3 : ∀ (u0 : ZMod 6) (u1 : ZMod 3) (u2 d : ZMod 6), d ≠ 0 →
    colC6_Q u0 u1 u2 ≠ colC6_Q u0 u1 (u2 + d) := by decide +kernel
private lemma chk_c6_4_d : ∀ (u0 : ZMod 6) (u1 : ZMod 3) (u2 x : ZMod 6), x ≠ 0 →
    colC6_Q u0 u1 u2 ≠ colC6_Q (u0 + x + x + x) (u1 + pi3C6 x + pi3C6 x) (u2 + x) := by decide +kernel

theorem colorable_seven_C6_m4 : (diagGraph C6 4).Colorable 7 := by
  let z (t : Fin 4 → C6) (j : Fin 4) : ZMod 6 := Multiplicative.toAdd (t j)
  let col : (Fin 4 → C6) → Fin 7 := fun t =>
    ⟨colC6_Q (z t 0 + z t 1 + z t 2) (pi3C6 (z t 0 + z t 1)) (z t 3), Nat.mod_lt _ (by norm_num)⟩
  have hrel : ∀ {t s : Fin 4 → C6}, t ≠ s →
      ((∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : C6, ∀ i, s i = x * t i)) → col t ≠ col s := by
    intro t s hne hr hc
    have hv := congrArg Fin.val hc; dsimp only [col] at hv
    rcases hr with ⟨i, hi⟩ | ⟨x, hx⟩
    · have hti : z t i ≠ z s i := fun h =>
        hne (funext fun j => if hj : j = i then hj ▸ Multiplicative.toAdd.injective h else hi j hj)
      let del : ZMod 6 := z s i - z t i
      have hdel : del ≠ 0 := sub_ne_zero.mpr hti.symm
      fin_cases i
      · have h1 : z s 1 = z t 1 := congrArg Multiplicative.toAdd (hi 1 (by decide)).symm
        have h2 : z s 2 = z t 2 := congrArg Multiplicative.toAdd (hi 2 (by decide)).symm
        have h3 : z s 3 = z t 3 := congrArg Multiplicative.toAdd (hi 3 (by decide)).symm
        have hs0 : z s 0 = z t 0 + del := (add_sub_cancel _ _).symm
        have eu0 : z s 0 + z s 1 + z s 2 = (z t 0 + z t 1 + z t 2) + del := by rw [hs0, h1, h2]; abel
        have eu1 : pi3C6 (z s 0 + z s 1) = pi3C6 (z t 0 + z t 1) + pi3C6 del := by
          rw [hs0, h1, show z t 0 + del + z t 1 = (z t 0 + z t 1) + del by abel, map_add]
        rw [eu0, eu1, h3] at hv
        exact chk_c6_4_01 _ _ _ _ hdel hv
      · have h0 : z s 0 = z t 0 := congrArg Multiplicative.toAdd (hi 0 (by decide)).symm
        have h2 : z s 2 = z t 2 := congrArg Multiplicative.toAdd (hi 2 (by decide)).symm
        have h3 : z s 3 = z t 3 := congrArg Multiplicative.toAdd (hi 3 (by decide)).symm
        have hs1 : z s 1 = z t 1 + del := (add_sub_cancel _ _).symm
        have eu0 : z s 0 + z s 1 + z s 2 = (z t 0 + z t 1 + z t 2) + del := by rw [h0, hs1, h2]; abel
        have eu1 : pi3C6 (z s 0 + z s 1) = pi3C6 (z t 0 + z t 1) + pi3C6 del := by
          rw [h0, hs1, show z t 0 + (z t 1 + del) = (z t 0 + z t 1) + del by abel, map_add]
        rw [eu0, eu1, h3] at hv
        exact chk_c6_4_01 _ _ _ _ hdel hv
      · have h0 : z s 0 = z t 0 := congrArg Multiplicative.toAdd (hi 0 (by decide)).symm
        have h1 : z s 1 = z t 1 := congrArg Multiplicative.toAdd (hi 1 (by decide)).symm
        have h3 : z s 3 = z t 3 := congrArg Multiplicative.toAdd (hi 3 (by decide)).symm
        have hs2 : z s 2 = z t 2 + del := (add_sub_cancel _ _).symm
        have eu0 : z s 0 + z s 1 + z s 2 = (z t 0 + z t 1 + z t 2) + del := by rw [h0, h1, hs2]; abel
        rw [eu0, h0, h1, h3] at hv
        exact chk_c6_4_2 _ _ _ _ hdel hv
      · have h0 : z s 0 = z t 0 := congrArg Multiplicative.toAdd (hi 0 (by decide)).symm
        have h1 : z s 1 = z t 1 := congrArg Multiplicative.toAdd (hi 1 (by decide)).symm
        have h2 : z s 2 = z t 2 := congrArg Multiplicative.toAdd (hi 2 (by decide)).symm
        have hs3 : z s 3 = z t 3 + del := (add_sub_cancel _ _).symm
        rw [h0, h1, h2, hs3] at hv
        exact chk_c6_4_3 _ _ _ _ hdel hv
    · let zx : ZMod 6 := Multiplicative.toAdd x
      have hzx : zx ≠ 0 := fun h =>
        have hx1 : x = 1 := Multiplicative.toAdd.injective (h.trans toAdd_one.symm)
        hne (funext fun j => by rw [hx j, hx1, one_mul])
      have hs : ∀ j : Fin 4, z s j = z t j + zx := fun j => by
        dsimp only [z, zx]; rw [hx j, toAdd_mul, add_comm]
      have eu0 : z s 0 + z s 1 + z s 2 = (z t 0 + z t 1 + z t 2) + zx + zx + zx := by
        rw [hs 0, hs 1, hs 2]; abel
      have eu1 : pi3C6 (z s 0 + z s 1) = pi3C6 (z t 0 + z t 1) + pi3C6 zx + pi3C6 zx := by
        rw [hs 0, hs 1, show (z t 0 + zx) + (z t 1 + zx) = (z t 0 + z t 1) + zx + zx by abel,
          map_add, map_add]
      rw [eu0, eu1, hs 3] at hv
      exact chk_c6_4_d _ _ _ _ hzx hv
  refine ⟨SimpleGraph.Coloring.mk col (fun {t s} hadj => ?_)⟩
  rw [diagGraph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj with ⟨hne, hr | hr⟩
  · exact hrel hne hr
  · exact (hrel hne.symm hr).symm

/-- **Exact chromatic number of `Γ_D(C₆, m)` for all even `m ≥ 4`:** `χ(Γ_D(C₆, m)) = 7`. -/
theorem chromaticNumber_C6_even_ge_four (m : ℕ) (hm : Even m) (h4 : 4 ≤ m) :
    (diagGraph C6 m).chromaticNumber = 7 := by
  have h7 : (7 : ℕ∞) = (6 : ℕ) + 1 := rfl
  rw [h7, SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  refine ⟨colorable_even_of_four C6 7 colorable_seven_C6_m4 m hm h4, ?_⟩
  have hnot := not_colorable_card_of_two_mul_odd C6 3 (by decide) (by decide) hm (by omega)
  simpa using hnot

/-! ### Complete Chromatic Sequence for Non-Abelian `S₃` (`m = 2, 3, 4, …`) -/

abbrev S3 : Type := Equiv.Perm (Fin 3)

private def sbitS3 (p : S3) : ZMod 2 := if Equiv.Perm.sign p = 1 then 0 else 1

private lemma sbitS3_mul : ∀ p q : S3, sbitS3 (p * q) = sbitS3 p + sbitS3 q := by decide

private def encS3 (p : S3) : Fin 6 :=
  ⟨2 * (p 2).val + (sbitS3 p).val, by
    have h1 : (p 2).val < 3 := (p 2).isLt
    have h2 : (sbitS3 p).val < 2 := ZMod.val_lt _
    omega⟩

private lemma encS3_inj : Function.Injective encS3 := by decide
private lemma pairS3_ne : ∀ p q : S3, p ≠ q → (p 2, sbitS3 p) ≠ (q 2, sbitS3 q) := by decide

def tblS3_2 : ℕ := 317896308961875702989823042569864
private def colS3_2 (a b : S3) : ℕ := tblS3_2 / 8 ^ (6 * (encS3 a).val + (encS3 b).val) % 8

private lemma chk_s3_2_0 : ∀ a a' b : S3, a ≠ a' → colS3_2 a b ≠ colS3_2 a' b := by decide +kernel
private lemma chk_s3_2_1 : ∀ a b b' : S3, b ≠ b' → colS3_2 a b ≠ colS3_2 a b' := by decide +kernel
private lemma chk_s3_2_d : ∀ x a b : S3, x ≠ 1 → colS3_2 a b ≠ colS3_2 (x * a) (x * b) := by decide +kernel

theorem colorable_eight_S3_m2 : (diagGraph S3 2).Colorable 8 := by
  let col : (Fin 2 → S3) → Fin 8 := fun t => ⟨colS3_2 (t 0) (t 1), Nat.mod_lt _ (by norm_num)⟩
  have hrel : ∀ {t s : Fin 2 → S3}, t ≠ s →
      ((∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : S3, ∀ i, s i = x * t i)) → col t ≠ col s := by
    intro t s hne hr hc
    have hv := congrArg Fin.val hc; dsimp only [col] at hv
    rcases hr with ⟨i, hi⟩ | ⟨x, hx⟩
    · have hti : t i ≠ s i := fun h =>
        hne (funext fun j => if hj : j = i then hj ▸ h else hi j hj)
      fin_cases i
      · rw [hi 1 (by decide)] at hv; exact chk_s3_2_0 _ _ _ hti hv
      · rw [hi 0 (by decide)] at hv; exact chk_s3_2_1 _ _ _ hti hv
    · have hx1 : x ≠ 1 := fun h => hne (funext fun j => by rw [hx j, h, one_mul])
      rw [hx 0, hx 1] at hv
      exact chk_s3_2_d _ _ _ hx1 hv
  refine ⟨SimpleGraph.Coloring.mk col (fun {t s} hadj => ?_)⟩
  rw [diagGraph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj with ⟨hne, hr | hr⟩
  · exact hrel hne hr
  · exact (hrel hne.symm hr).symm

theorem chromaticNumber_S3_m2 : (diagGraph S3 2).chromaticNumber = 8 := by
  have hcardS3 : Fintype.card S3 = 6 := by decide
  have h2 := (card_add_two_le_chromaticNumber_m2_of_two_mul_odd S3 (k := 3) (by decide) hcardS3).2
  rw [hcardS3] at h2
  exact le_antisymm colorable_eight_S3_m2.chromaticNumber_le h2

/-- 324-entry right-`K₄`-invariant proper 7-colouring of non-abelian `Γ_D(S₃, 4)`. -/
def tblS3_4 : ℕ := 4912814906015198032556263763200495039307904882534584019055793741613475121702390931355162572859357663371929098915097458236455984828941121104346092379494517227710987320660079719519102308524752723732847033852206010064185385485990018304644681391241635376633684854605320471473383

def colS3_Q (e0 : Fin 6) (u1 u2 u3 : Fin 3) (sb : ZMod 2) : ℕ :=
  tblS3_4 / 7 ^ ((((e0.val * 3 + u1.val) * 3 + u2.val) * 3 + u3.val) * 2 + sb.val) % 7

private lemma chk_s3_4_0 : ∀ (e0 e0' : Fin 6) (u1 u2 u3 : Fin 3) (sb : ZMod 2), e0 ≠ e0' →
    colS3_Q e0 u1 u2 u3 sb ≠ colS3_Q e0' u1 u2 u3 sb := by decide +kernel
private lemma chk_s3_4_1 : ∀ (e0 : Fin 6) (u1 v1 u2 u3 : Fin 3) (sb dsb : ZMod 2),
    (u1, sb) ≠ (v1, sb + dsb) →
    colS3_Q e0 u1 u2 u3 sb ≠ colS3_Q e0 v1 u2 u3 (sb + dsb) := by decide +kernel
private lemma chk_s3_4_2 : ∀ (e0 : Fin 6) (u1 u2 v2 u3 : Fin 3) (sb dsb : ZMod 2),
    (u2, sb) ≠ (v2, sb + dsb) →
    colS3_Q e0 u1 u2 u3 sb ≠ colS3_Q e0 u1 v2 u3 (sb + dsb) := by decide +kernel
private lemma chk_s3_4_3 : ∀ (e0 : Fin 6) (u1 u2 u3 v3 : Fin 3) (sb dsb : ZMod 2),
    (u3, sb) ≠ (v3, sb + dsb) →
    colS3_Q e0 u1 u2 u3 sb ≠ colS3_Q e0 u1 u2 v3 (sb + dsb) := by decide +kernel
private lemma chk_s3_4_d : ∀ (x t0 : S3) (u1 u2 u3 : Fin 3) (sb : ZMod 2), x ≠ 1 →
    colS3_Q (encS3 t0) u1 u2 u3 sb ≠
      colS3_Q (encS3 (x * t0)) (x u1) (x u2) (x u3) (sb + sbitS3 x) := by decide +kernel

theorem colorable_seven_S3_m4 : (diagGraph S3 4).Colorable 7 := by
  let col : (Fin 4 → S3) → Fin 7 := fun t =>
    ⟨colS3_Q (encS3 (t 0)) (t 1 2) (t 2 2) (t 3 2) (sbitS3 (t 1) + sbitS3 (t 2) + sbitS3 (t 3)),
      Nat.mod_lt _ (by norm_num)⟩
  have hrel : ∀ {t s : Fin 4 → S3}, t ≠ s →
      ((∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : S3, ∀ i, s i = x * t i)) → col t ≠ col s := by
    intro t s hne hr hc
    have hv := congrArg Fin.val hc; dsimp only [col] at hv
    rcases hr with ⟨i, hi⟩ | ⟨x, hx⟩
    · have hti : t i ≠ s i := fun h =>
        hne (funext fun j => if hj : j = i then hj ▸ h else hi j hj)
      fin_cases i
      · rw [hi 1 (by decide), hi 2 (by decide), hi 3 (by decide)] at hv
        exact chk_s3_4_0 _ _ _ _ _ _ (fun h => hti (encS3_inj h)) hv
      · have h0 := hi 0 (by decide)
        have h2 := hi 2 (by decide)
        have h3 := hi 3 (by decide)
        let dsb : ZMod 2 := sbitS3 (s 1) - sbitS3 (t 1)
        have hsb : sbitS3 (s 1) + sbitS3 (s 2) + sbitS3 (s 3) =
            (sbitS3 (t 1) + sbitS3 (t 2) + sbitS3 (t 3)) + dsb := by rw [← h2, ← h3]; dsimp only [dsb]; abel
        have hpne : (t 1 2, sbitS3 (t 1) + sbitS3 (t 2) + sbitS3 (t 3)) ≠
            (s 1 2, (sbitS3 (t 1) + sbitS3 (t 2) + sbitS3 (t 3)) + dsb) := by
          intro hp
          apply pairS3_ne (t 1) (s 1) hti
          have hp1 := (Prod.mk.inj hp).1
          have hp2 := (Prod.mk.inj hp).2
          have hd0 : dsb = 0 := by simpa using hp2.symm
          exact Prod.ext hp1 (sub_eq_zero.mp hd0).symm
        rw [hsb, ← h0, ← h2, ← h3] at hv
        exact chk_s3_4_1 _ _ _ _ _ _ _ hpne hv
      · have h0 := hi 0 (by decide)
        have h1 := hi 1 (by decide)
        have h3 := hi 3 (by decide)
        let dsb : ZMod 2 := sbitS3 (s 2) - sbitS3 (t 2)
        have hsb : sbitS3 (s 1) + sbitS3 (s 2) + sbitS3 (s 3) =
            (sbitS3 (t 1) + sbitS3 (t 2) + sbitS3 (t 3)) + dsb := by rw [← h1, ← h3]; dsimp only [dsb]; abel
        have hpne : (t 2 2, sbitS3 (t 1) + sbitS3 (t 2) + sbitS3 (t 3)) ≠
            (s 2 2, (sbitS3 (t 1) + sbitS3 (t 2) + sbitS3 (t 3)) + dsb) := by
          intro hp
          apply pairS3_ne (t 2) (s 2) hti
          have hp1 := (Prod.mk.inj hp).1
          have hp2 := (Prod.mk.inj hp).2
          have hd0 : dsb = 0 := by simpa using hp2.symm
          exact Prod.ext hp1 (sub_eq_zero.mp hd0).symm
        rw [hsb, ← h0, ← h1, ← h3] at hv
        exact chk_s3_4_2 _ _ _ _ _ _ _ hpne hv
      · have h0 := hi 0 (by decide)
        have h1 := hi 1 (by decide)
        have h2 := hi 2 (by decide)
        let dsb : ZMod 2 := sbitS3 (s 3) - sbitS3 (t 3)
        have hsb : sbitS3 (s 1) + sbitS3 (s 2) + sbitS3 (s 3) =
            (sbitS3 (t 1) + sbitS3 (t 2) + sbitS3 (t 3)) + dsb := by rw [← h1, ← h2]; dsimp only [dsb]; abel
        have hpne : (t 3 2, sbitS3 (t 1) + sbitS3 (t 2) + sbitS3 (t 3)) ≠
            (s 3 2, (sbitS3 (t 1) + sbitS3 (t 2) + sbitS3 (t 3)) + dsb) := by
          intro hp
          apply pairS3_ne (t 3) (s 3) hti
          have hp1 := (Prod.mk.inj hp).1
          have hp2 := (Prod.mk.inj hp).2
          have hd0 : dsb = 0 := by simpa using hp2.symm
          exact Prod.ext hp1 (sub_eq_zero.mp hd0).symm
        rw [hsb, ← h0, ← h1, ← h2] at hv
        exact chk_s3_4_3 _ _ _ _ _ _ _ hpne hv
    · have hx1 : x ≠ 1 := fun h => hne (funext fun j => by rw [hx j, h, one_mul])
      have h2x : ∀ a : ZMod 2, a + a = 0 := by decide
      have hsb : sbitS3 (s 1) + sbitS3 (s 2) + sbitS3 (s 3) =
          (sbitS3 (t 1) + sbitS3 (t 2) + sbitS3 (t 3)) + sbitS3 x := by
        rw [hx 1, hx 2, hx 3, sbitS3_mul, sbitS3_mul, sbitS3_mul]
        calc
          (sbitS3 x + sbitS3 (t 1)) + (sbitS3 x + sbitS3 (t 2)) + (sbitS3 x + sbitS3 (t 3)) =
              (sbitS3 (t 1) + sbitS3 (t 2) + sbitS3 (t 3)) + (sbitS3 x + sbitS3 x) + sbitS3 x := by abel
          _ = (sbitS3 (t 1) + sbitS3 (t 2) + sbitS3 (t 3)) + sbitS3 x := by rw [h2x, add_zero]
      rw [hx 0, hsb, hx 1, hx 2, hx 3] at hv
      exact chk_s3_4_d x (t 0) (t 1 2) (t 2 2) (t 3 2) _ hx1 hv
  refine ⟨SimpleGraph.Coloring.mk col (fun {t s} hadj => ?_)⟩
  rw [diagGraph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj with ⟨hne, hr | hr⟩
  · exact hrel hne hr
  · exact (hrel hne.symm hr).symm

/-- **Exact chromatic number of `Γ_D(S₃, m)` for all even `m ≥ 4`:** `χ(Γ_D(S₃, m)) = 7`. -/
theorem chromaticNumber_S3_even_ge_four (m : ℕ) (hm : Even m) (h4 : 4 ≤ m) :
    (diagGraph S3 m).chromaticNumber = 7 := by
  have hcardS3 : Fintype.card S3 = 6 := by decide
  have h7 : (7 : ℕ∞) = (6 : ℕ) + 1 := rfl
  rw [h7, SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  refine ⟨colorable_even_of_four S3 7 colorable_seven_S3_m4 m hm h4, ?_⟩
  have hnot := not_colorable_card_of_two_mul_odd S3 3 (by decide) hcardS3 hm (by omega)
  rwa [hcardS3] at hnot

/-! ## Part IV: Full Theorem 5 (`C₈` & Every Group `T` with `Syl₂(T) ≅ C₈`) & Theorem 7 (`C₁₂`) -/

abbrev C8 : Type := Multiplicative (ZMod 8)

def tblC8_2 : ℕ := 9876543287954621694217080431698735802149126978532317056476543210
def colC8_2 (a b : ZMod 8) : ℕ := tblC8_2 / 10 ^ (8 * a.val + b.val) % 10

private lemma chk_c8_2_0 : ∀ a a' b : ZMod 8, a ≠ a' → colC8_2 a b ≠ colC8_2 a' b := by decide +kernel
private lemma chk_c8_2_1 : ∀ a b b' : ZMod 8, b ≠ b' → colC8_2 a b ≠ colC8_2 a b' := by decide +kernel
private lemma chk_c8_2_d : ∀ x a b : ZMod 8, x ≠ 0 → colC8_2 a b ≠ colC8_2 (x + a) (x + b) := by decide +kernel

theorem colorable_ten_C8_m2 : (diagGraph C8 2).Colorable 10 := by
  let col : (Fin 2 → C8) → Fin 10 := fun t =>
    ⟨colC8_2 (Multiplicative.toAdd (t 0)) (Multiplicative.toAdd (t 1)), Nat.mod_lt _ (by norm_num)⟩
  have hrel : ∀ {t s : Fin 2 → C8}, t ≠ s →
      ((∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : C8, ∀ i, s i = x * t i)) → col t ≠ col s := by
    intro t s hne hr hc
    have hv := congrArg Fin.val hc; dsimp only [col] at hv
    rcases hr with ⟨i, hi⟩ | ⟨x, hx⟩
    · have hti : Multiplicative.toAdd (t i) ≠ Multiplicative.toAdd (s i) := fun h =>
        hne (funext fun j => if hj : j = i then hj ▸ Multiplicative.toAdd.injective h else hi j hj)
      fin_cases i
      · rw [hi 1 (by decide)] at hv; exact chk_c8_2_0 _ _ _ hti hv
      · rw [hi 0 (by decide)] at hv; exact chk_c8_2_1 _ _ _ hti hv
    · have hx0 : Multiplicative.toAdd x ≠ 0 := fun h =>
        have hx1 : x = 1 := Multiplicative.toAdd.injective (h.trans toAdd_one.symm)
        hne (funext fun j => by rw [hx j, hx1, one_mul])
      rw [hx 0, hx 1] at hv; simp only [toAdd_mul] at hv
      exact chk_c8_2_d _ _ _ hx0 hv
  refine ⟨SimpleGraph.Coloring.mk col (fun {t s} hadj => ?_)⟩
  rw [diagGraph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj with ⟨hne, hr | hr⟩
  · exact hrel hne hr
  · exact (hrel hne.symm hr).symm

theorem chromaticNumber_C8_m2 : (diagGraph C8 2).chromaticNumber = 10 := by
  have hprod : (∏ x : C8, (MonoidHom.id C8) x) ≠ 1 := by decide
  have hnot9 : ¬ (diagGraph C8 2).Colorable 9 := by
    have hc : Fintype.card C8 + 1 = 9 := by decide
    rw [← hc]
    exact not_colorable_card_add_one_m2_of_prod_hom_ne_one (MonoidHom.id C8) hprod
  have h10 : (10 : ℕ∞) = (9 : ℕ) + 1 := rfl
  rw [h10, SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨colorable_ten_C8_m2, hnot9⟩

def tblC8_4 : ℕ := 44149168737471488578377572613660444525181282364482558739430478244400450993526743533906329277982343503918842605987397142433548205996836394345369356218096204892496931474762399283220909195003738511037840648777912788891275801349261257005374832816769631855642436017342779245351095337624133257659397894172277764183941763837760446377997656529445380346156128229194950204721334289523313108068745736781711732712130607201906599181429621227111944997899919508229880994188480

def colC8_Q (u0 u1 : ZMod 8) (u2 : ZMod 2) (u3 : ZMod 4) : ℕ :=
  tblC8_4 / 8 ^ (((u0.val * 8 + u1.val) * 2 + u2.val) * 4 + u3.val) % 8

private def pi2C8 : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
private def pi4C8 : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)

private lemma chk_c8_4_0 : ∀ (u0 d u1 : ZMod 8) (u2 : ZMod 2) (u3 : ZMod 4), d ≠ 0 →
    colC8_Q u0 u1 u2 u3 ≠ colC8_Q (u0 + d) u1 u2 u3 := by decide +kernel
private lemma chk_c8_4_1 : ∀ (u0 u1 d : ZMod 8) (u2 : ZMod 2) (u3 : ZMod 4), d ≠ 0 →
    colC8_Q u0 u1 u2 u3 ≠ colC8_Q u0 (u1 + d) (u2 + pi2C8 d) u3 := by decide +kernel
private lemma chk_c8_4_2 : ∀ (u0 u1 d : ZMod 8) (u2 : ZMod 2) (u3 : ZMod 4), d ≠ 0 →
    colC8_Q u0 u1 u2 u3 ≠ colC8_Q u0 (u1 + d) u2 u3 := by decide +kernel
private lemma chk_c8_4_3 : ∀ (u0 u1 d : ZMod 8) (u2 : ZMod 2) (u3 : ZMod 4), d ≠ 0 →
    colC8_Q u0 u1 u2 u3 ≠ colC8_Q u0 (u1 + d) u2 (u3 + pi4C8 d) := by decide +kernel
private lemma chk_c8_4_d : ∀ (u0 u1 x : ZMod 8) (u2 : ZMod 2) (u3 : ZMod 4), x ≠ 0 →
    colC8_Q u0 u1 u2 u3 ≠ colC8_Q (u0 + x) (u1 + x + x + x) (u2 + pi2C8 x) (u3 + pi4C8 x) := by
  decide +kernel

theorem colorable_eight_C8_m4 : (diagGraph C8 4).Colorable 8 := by
  let z (t : Fin 4 → C8) (j : Fin 4) : ZMod 8 := Multiplicative.toAdd (t j)
  let col : (Fin 4 → C8) → Fin 8 := fun t =>
    ⟨colC8_Q (z t 0) (z t 1 + z t 2 + z t 3) (pi2C8 (z t 1)) (pi4C8 (z t 3)),
      Nat.mod_lt _ (by norm_num)⟩
  have hrel : ∀ {t s : Fin 4 → C8}, t ≠ s →
      ((∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : C8, ∀ i, s i = x * t i)) → col t ≠ col s := by
    intro t s hne hr hc
    have hv := congrArg Fin.val hc; dsimp only [col] at hv
    rcases hr with ⟨i, hi⟩ | ⟨x, hx⟩
    · have hti : z t i ≠ z s i := fun h =>
        hne (funext fun j => if hj : j = i then hj ▸ Multiplicative.toAdd.injective h else hi j hj)
      let del : ZMod 8 := z s i - z t i
      have hdel : del ≠ 0 := sub_ne_zero.mpr hti.symm
      fin_cases i
      · have h1 : z s 1 = z t 1 := congrArg Multiplicative.toAdd (hi 1 (by decide)).symm
        have h2 : z s 2 = z t 2 := congrArg Multiplicative.toAdd (hi 2 (by decide)).symm
        have h3 : z s 3 = z t 3 := congrArg Multiplicative.toAdd (hi 3 (by decide)).symm
        have hs0 : z s 0 = z t 0 + del := (add_sub_cancel _ _).symm
        rw [hs0, h1, h2, h3] at hv
        exact chk_c8_4_0 _ _ _ _ _ hdel hv
      · have h0 : z s 0 = z t 0 := congrArg Multiplicative.toAdd (hi 0 (by decide)).symm
        have h2 : z s 2 = z t 2 := congrArg Multiplicative.toAdd (hi 2 (by decide)).symm
        have h3 : z s 3 = z t 3 := congrArg Multiplicative.toAdd (hi 3 (by decide)).symm
        have hs1 : z s 1 = z t 1 + del := (add_sub_cancel _ _).symm
        have eu1 : z s 1 + z s 2 + z s 3 = (z t 1 + z t 2 + z t 3) + del := by rw [hs1, h2, h3]; abel
        have eu2 : pi2C8 (z s 1) = pi2C8 (z t 1) + pi2C8 del := by rw [hs1, map_add]
        rw [h0, eu1, eu2, h3] at hv
        exact chk_c8_4_1 _ _ _ _ _ hdel hv
      · have h0 : z s 0 = z t 0 := congrArg Multiplicative.toAdd (hi 0 (by decide)).symm
        have h1 : z s 1 = z t 1 := congrArg Multiplicative.toAdd (hi 1 (by decide)).symm
        have h3 : z s 3 = z t 3 := congrArg Multiplicative.toAdd (hi 3 (by decide)).symm
        have hs2 : z s 2 = z t 2 + del := (add_sub_cancel _ _).symm
        have eu1 : z s 1 + z s 2 + z s 3 = (z t 1 + z t 2 + z t 3) + del := by rw [h1, hs2, h3]; abel
        rw [h0, eu1, h1, h3] at hv
        exact chk_c8_4_2 _ _ _ _ _ hdel hv
      · have h0 : z s 0 = z t 0 := congrArg Multiplicative.toAdd (hi 0 (by decide)).symm
        have h1 : z s 1 = z t 1 := congrArg Multiplicative.toAdd (hi 1 (by decide)).symm
        have h2 : z s 2 = z t 2 := congrArg Multiplicative.toAdd (hi 2 (by decide)).symm
        have hs3 : z s 3 = z t 3 + del := (add_sub_cancel _ _).symm
        have eu1 : z s 1 + z s 2 + z s 3 = (z t 1 + z t 2 + z t 3) + del := by rw [h1, h2, hs3]; abel
        have eu3 : pi4C8 (z s 3) = pi4C8 (z t 3) + pi4C8 del := by rw [hs3, map_add]
        rw [h0, eu1, h1, eu3] at hv
        exact chk_c8_4_3 _ _ _ _ _ hdel hv
    · let zx : ZMod 8 := Multiplicative.toAdd x
      have hzx : zx ≠ 0 := fun h =>
        have hx1 : x = 1 := Multiplicative.toAdd.injective (h.trans toAdd_one.symm)
        hne (funext fun j => by rw [hx j, hx1, one_mul])
      have hs : ∀ j : Fin 4, z s j = z t j + zx := fun j => by dsimp only [z, zx]; rw [hx j, toAdd_mul, add_comm]
      have eu1 : z s 1 + z s 2 + z s 3 = (z t 1 + z t 2 + z t 3) + zx + zx + zx := by rw [hs 1, hs 2, hs 3]; abel
      rw [hs 0, eu1, hs 1, map_add, hs 3, map_add] at hv
      exact chk_c8_4_d _ _ _ _ _ hzx hv
  refine ⟨SimpleGraph.Coloring.mk col (fun {t s} hadj => ?_)⟩
  rw [diagGraph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj with ⟨hne, hr | hr⟩
  · exact hrel hne hr
  · exact (hrel hne.symm hr).symm

theorem colorable_eight_C8_ge_three {m : ℕ} (hm : 3 ≤ m) : (diagGraph C8 m).Colorable 8 := by
  rcases Nat.even_or_odd m with heven | hodd
  · have h4 : 4 ≤ m := by obtain ⟨r, rfl⟩ := heven; omega
    exact colorable_even_of_four C8 8 colorable_eight_C8_m4 m heven h4
  · have hc : Fintype.card C8 = 8 := by decide
    have hcol := colorable_odd C8 hodd
    rwa [hc] at hcol

theorem chromaticNumber_C8_ge_three (m : ℕ) (hm : 3 ≤ m) : (diagGraph C8 m).chromaticNumber = 8 := by
  have hge : (8 : ℕ∞) ≤ (diagGraph C8 m).chromaticNumber := by
    have hc : Fintype.card C8 = 8 := by decide
    simpa [hc] using card_le_chromaticNumber C8 (by omega)
  exact le_antisymm (colorable_eight_C8_ge_three hm).chromaticNumber_le hge

/-- Inductive Cayley index-2 step for cyclic Sylow 2-subgroups. -/
private lemma cayley_index_two_step {G : Type} [Group G] [Fintype G] {a k : ℕ}
    (ha : 1 ≤ a) (hk : Odd k) (hcard : Fintype.card G = 2 ^ a * k)
    {g : G} (hg : orderOf g = 2 ^ a) :
    ∃ (N : Subgroup G), ∃ (_ : Fintype N),
      Fintype.card N = 2 ^ (a - 1) * k ∧
      (∃ g' : N, g'.1 = g ^ 2 ∧ orderOf g' = 2 ^ (a - 1)) ∧
      (∀ x : G, x ^ k = 1 → x ∈ N) := by
  classical
  let ψ : G →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom G G)
  have hψg : ψ g = -1 := sign_leftMul_eq_neg_one ha hk hcard hg
  let N : Subgroup G := ψ.ker
  let eqv := kerBoolEquiv ψ g hψg
  have hce : Fintype.card (N × Bool) = Fintype.card G := Fintype.card_congr eqv
  rw [Fintype.card_prod, Fintype.card_bool, hcard] at hce
  have hNcard : Fintype.card N = 2 ^ (a - 1) * k := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [pow_succ', mul_assoc] at hce
    simp only [Nat.add_sub_cancel]
    omega
  have hg2_mem : g ^ 2 ∈ N := by
    rw [MonoidHom.mem_ker, map_pow, hψg]
    decide
  let g' : N := ⟨g ^ 2, hg2_mem⟩
  have hg'_ord : orderOf g' = 2 ^ (a - 1) := by
    rw [Subgroup.orderOf_mk, orderOf_pow' g (by norm_num : 2 ≠ 0), hg]
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have hgcd : Nat.gcd (2 ^ (b + 1)) 2 = 2 :=
      Nat.gcd_eq_right (by rw [pow_succ']; exact dvd_mul_right 2 (2 ^ b))
    rw [hgcd, pow_succ', Nat.mul_div_cancel_left _ (by norm_num), Nat.add_sub_cancel]
  refine ⟨N, inferInstance, hNcard, ⟨g', rfl, hg'_ord⟩, fun x hxk => ?_⟩
  rw [MonoidHom.mem_ker]
  have h1 : (ψ x) ^ k = 1 := by rw [← map_pow, hxk, map_one]
  rcases Int.units_eq_one_or (ψ x) with h | h
  · exact h
  · rw [h, hk.neg_one_pow] at h1
    exact absurd h1 (by decide)

/-- **Full Theorem 5 (`Syl₂(T) ≅ C₈`):** For **every** finite group `T` of order `8k` (`k` odd)
containing an element `g` of order `8`, and **every** `m ≥ 3`, `χ(Γ_D(T, m)) = |T|`. -/
theorem chromaticNumber_of_syl2_C8 (T : Type) [Group T] [Fintype T] {k : ℕ} (hk : Odd k)
    (hcard : Fintype.card T = 8 * k) {g : T} (hg : orderOf g = 8) {m : ℕ} (hm : 3 ≤ m) :
    (diagGraph T m).chromaticNumber = Fintype.card T := by
  classical
  obtain ⟨N1, _, hcard1, ⟨g1, _, hg1⟩, hmem1⟩ :=
    cayley_index_two_step (G := T) (a := 3) (by omega) hk (by simpa using hcard) (by simpa using hg)
  obtain ⟨N2, _, hcard2, ⟨g2, _, hg2⟩, hmem2⟩ :=
    cayley_index_two_step (G := N1) (a := 2) (by omega) hk (by simpa using hcard1) (by simpa using hg1)
  obtain ⟨N3, _, hcard3, _, hmem3⟩ :=
    cayley_index_two_step (G := N2) (a := 1) (by omega) hk (by simpa using hcard2) (by simpa using hg2)
  let emb : N2 →* T := N1.subtype.comp N2.subtype
  have hemb_inj : Function.Injective emb := N1.subtype_injective.comp N2.subtype_injective
  let K : Subgroup T := N3.map emb
  have hKcard : Fintype.card K = k := by
    have heqv := Subgroup.equivMapOfInjective N3 emb hemb_inj
    have hc := Fintype.card_congr heqv.toEquiv
    simpa [K, hc] using hcard3
  have hmemK : ∀ x : T, x ∈ K ↔ x ^ k = 1 := by
    intro x
    constructor
    · intro hx
      have hpow : (⟨x, hx⟩ : K) ^ (Fintype.card K) = 1 := pow_card_eq_one
      rw [hKcard] at hpow
      exact congrArg Subtype.val hpow
    · intro hxk
      have hx1 : x ∈ N1 := hmem1 x hxk
      have hxk1 : (⟨x, hx1⟩ : N1) ^ k = 1 := Subtype.ext hxk
      have hx2 : (⟨x, hx1⟩ : N1) ∈ N2 := hmem2 _ hxk1
      have hxk2 : (⟨⟨x, hx1⟩, hx2⟩ : N2) ^ k = 1 := Subtype.ext hxk1
      have hx3 : (⟨⟨x, hx1⟩, hx2⟩ : N2) ∈ N3 := hmem3 _ hxk2
      exact ⟨⟨⟨x, hx1⟩, hx2⟩, hx3, rfl⟩
  have : K.Normal := ⟨fun x hx t => by
    rw [hmemK] at hx ⊢
    rw [conj_pow, hx]
    simp⟩
  have hk_pos : 0 < k := by obtain ⟨r, rfl⟩ := hk; omega
  have hQcard : Fintype.card (T ⧸ K) = 8 := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup K
    rw [Nat.card_eq_fintype_card (α := T), Nat.card_eq_fintype_card (α := T ⧸ K),
      Nat.card_eq_fintype_card (α := K), hcard, hKcard] at hlag
    exact (Nat.mul_left_inj (by omega : k ≠ 0)).mp (by linarith)
  let q : T ⧸ K := QuotientGroup.mk' K g
  have hq8 : q ^ 8 = 1 := by
    change (QuotientGroup.mk' K g) ^ 8 = 1
    rw [← map_pow, ← hg, pow_orderOf_eq_one, map_one]
  have hq_mod : ∀ n : ℕ, q ^ (n % 8) = q ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n 8]
    rw [pow_add, pow_mul, hq8, one_pow, one_mul]
  let φ : C8 →* (T ⧸ K) := {
    toFun := fun x => q ^ (Multiplicative.toAdd x).val
    map_one' := by simp
    map_mul' := fun x y => by
      rw [toAdd_mul, ZMod.val_add, hq_mod, pow_add]
  }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    let r := (Multiplicative.toAdd x).val
    have hr8 : r < 8 := ZMod.val_lt _
    have hgrK : g ^ r ∈ K := by
      rw [← QuotientGroup.eq_one_iff]
      change (QuotientGroup.mk' K (g ^ r)) = 1
      rw [map_pow]
      exact hx
    have hgrk : g ^ (r * k) = 1 := by rw [pow_mul]; exact (hmemK (g ^ r)).mp hgrK
    have hdvd : 8 ∣ r * k := by rw [← hg]; exact orderOf_dvd_of_pow_eq_one hgrk
    have hcop : Nat.Coprime 8 k := by
      have hc2 : Nat.Coprime 2 k := Nat.coprime_two_left.mpr hk
      simpa using hc2.pow_left 3
    have hdvd_r : 8 ∣ r := hcop.dvd_of_dvd_mul_right hdvd
    have hr0 : r = 0 := by omega
    apply Multiplicative.toAdd.injective
    exact ZMod.val_injective 8 hr0
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by rw [hQcard]; decide⟩
  let eQ : (T ⧸ K) ≃* C8 := (MulEquiv.ofBijective φ hφ_bij).symm
  have hcolQ : (diagGraph (T ⧸ K) m).Colorable 8 :=
    colorable_of_mulEquiv eQ m 8 (colorable_eight_C8_ge_three hm)
  have hcolK : (diagGraph K m).Colorable k := by
    have hKodd : Odd (Fintype.card K) := by rwa [hKcard]
    have hKeq := chromaticNumber_of_odd_card K hKodd (m := m) (by omega)
    rw [hKcard] at hKeq
    exact SimpleGraph.chromaticNumber_le_iff_colorable.mp (le_of_eq hKeq)
  have hcolT : (diagGraph T m).Colorable (Fintype.card T) := by
    rw [hcard]
    exact colorable_mul_of_normal T K m 8 k hcolQ hcolK
  exact le_antisymm hcolT.chromaticNumber_le (card_le_chromaticNumber T (by omega))

/-! ### Theorem 7 (`C₁₂` Rescue of `C₄`): `χ(Γ_D(C₁₂, m)) = 12` for all `m ≥ 3` -/

abbrev C12 : Type := Multiplicative (ZMod 12)

def tblC12_f : ℕ := 234213427833583950690545130573613793608906157710184330255028289761914523818394817026156815411719394506738877826831140583832647761723894586815749460098991311297519800236531354309806873571921046414115908386160

def fC12 (s : ZMod 12) (p1 p2 : ZMod 4) : ZMod 12 :=
  ((tblC12_f / 12 ^ (16 * s.val + 4 * p1.val + p2.val) % 12 : ℕ) : ZMod 12)

private def pi4C12 : ZMod 12 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4)

private lemma chk_c12_1 : ∀ (s d : ZMod 12) (p1 p2 : ZMod 4), d ≠ 0 →
    fC12 s p1 p2 ≠ fC12 (s + d) (p1 + pi4C12 d) p2 := by decide +kernel
private lemma chk_c12_2 : ∀ (s d : ZMod 12) (p1 p2 : ZMod 4), d ≠ 0 →
    fC12 s p1 p2 ≠ fC12 (s + d) p1 (p2 + pi4C12 d) := by decide +kernel
private lemma chk_c12_3 : ∀ (s d : ZMod 12) (p1 p2 : ZMod 4), d ≠ 0 →
    fC12 s p1 p2 ≠ fC12 (s + d) p1 p2 := by decide +kernel
private lemma chk_c12_d : ∀ (s x : ZMod 12) (p1 p2 : ZMod 4), x ≠ 0 →
    fC12 (s + x + x + x) (p1 + pi4C12 x) (p2 + pi4C12 x) - fC12 s p1 p2 ≠ x := by decide +kernel

theorem colorable_twelve_C12_m4 : (diagGraph C12 4).Colorable 12 := by
  let z (t : Fin 4 → C12) (j : Fin 4) : ZMod 12 := Multiplicative.toAdd (t j)
  let raw (t : Fin 4 → C12) : ZMod 12 :=
    z t 0 - fC12 (z t 1 + z t 2 + z t 3) (pi4C12 (z t 1)) (pi4C12 (z t 2))
  let col : (Fin 4 → C12) → Fin 12 := fun t => ⟨(raw t).val, ZMod.val_lt _⟩
  have hrel : ∀ {t s : Fin 4 → C12}, t ≠ s →
      ((∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : C12, ∀ i, s i = x * t i)) → col t ≠ col s := by
    intro t s hne hr hc
    have hraw : raw t = raw s := ZMod.val_injective 12 (congrArg Fin.val hc)
    dsimp only [raw] at hraw
    rcases hr with ⟨i, hi⟩ | ⟨x, hx⟩
    · have hti : z t i ≠ z s i := fun h =>
        hne (funext fun j => if hj : j = i then hj ▸ Multiplicative.toAdd.injective h else hi j hj)
      let del : ZMod 12 := z s i - z t i
      have hdel : del ≠ 0 := sub_ne_zero.mpr hti.symm
      fin_cases i
      · have h1 : z s 1 = z t 1 := congrArg Multiplicative.toAdd (hi 1 (by decide)).symm
        have h2 : z s 2 = z t 2 := congrArg Multiplicative.toAdd (hi 2 (by decide)).symm
        have h3 : z s 3 = z t 3 := congrArg Multiplicative.toAdd (hi 3 (by decide)).symm
        rw [h1, h2, h3] at hraw
        exact hti (sub_left_inj.mp hraw)
      · have h0 : z s 0 = z t 0 := congrArg Multiplicative.toAdd (hi 0 (by decide)).symm
        have h2 : z s 2 = z t 2 := congrArg Multiplicative.toAdd (hi 2 (by decide)).symm
        have h3 : z s 3 = z t 3 := congrArg Multiplicative.toAdd (hi 3 (by decide)).symm
        have hs1 : z s 1 = z t 1 + del := (add_sub_cancel _ _).symm
        have hf_eq : fC12 (z t 1 + z t 2 + z t 3) (pi4C12 (z t 1)) (pi4C12 (z t 2)) =
            fC12 ((z t 1 + z t 2 + z t 3) + del) (pi4C12 (z t 1) + pi4C12 del) (pi4C12 (z t 2)) := by
          rw [h0, hs1, h2, h3, show z t 1 + del + z t 2 + z t 3 = (z t 1 + z t 2 + z t 3) + del by abel,
            map_add] at hraw
          exact sub_right_inj.mp hraw
        exact chk_c12_1 _ _ _ _ hdel hf_eq
      · have h0 : z s 0 = z t 0 := congrArg Multiplicative.toAdd (hi 0 (by decide)).symm
        have h1 : z s 1 = z t 1 := congrArg Multiplicative.toAdd (hi 1 (by decide)).symm
        have h3 : z s 3 = z t 3 := congrArg Multiplicative.toAdd (hi 3 (by decide)).symm
        have hs2 : z s 2 = z t 2 + del := (add_sub_cancel _ _).symm
        have hf_eq : fC12 (z t 1 + z t 2 + z t 3) (pi4C12 (z t 1)) (pi4C12 (z t 2)) =
            fC12 ((z t 1 + z t 2 + z t 3) + del) (pi4C12 (z t 1)) (pi4C12 (z t 2) + pi4C12 del) := by
          rw [h0, h1, hs2, h3, show z t 1 + (z t 2 + del) + z t 3 = (z t 1 + z t 2 + z t 3) + del by abel,
            map_add] at hraw
          exact sub_right_inj.mp hraw
        exact chk_c12_2 _ _ _ _ hdel hf_eq
      · have h0 : z s 0 = z t 0 := congrArg Multiplicative.toAdd (hi 0 (by decide)).symm
        have h1 : z s 1 = z t 1 := congrArg Multiplicative.toAdd (hi 1 (by decide)).symm
        have h2 : z s 2 = z t 2 := congrArg Multiplicative.toAdd (hi 2 (by decide)).symm
        have hs3 : z s 3 = z t 3 + del := (add_sub_cancel _ _).symm
        have hf_eq : fC12 (z t 1 + z t 2 + z t 3) (pi4C12 (z t 1)) (pi4C12 (z t 2)) =
            fC12 ((z t 1 + z t 2 + z t 3) + del) (pi4C12 (z t 1)) (pi4C12 (z t 2)) := by
          rw [h0, h1, h2, hs3, show z t 1 + z t 2 + (z t 3 + del) = (z t 1 + z t 2 + z t 3) + del by abel] at hraw
          exact sub_right_inj.mp hraw
        exact chk_c12_3 _ _ _ _ hdel hf_eq
    · let zx : ZMod 12 := Multiplicative.toAdd x
      have hzx : zx ≠ 0 := fun h =>
        have hx1 : x = 1 := Multiplicative.toAdd.injective (h.trans toAdd_one.symm)
        hne (funext fun j => by rw [hx j, hx1, one_mul])
      have hs : ∀ j : Fin 4, z s j = z t j + zx := fun j => by dsimp only [z, zx]; rw [hx j, toAdd_mul, add_comm]
      have hf_diff : fC12 ((z t 1 + z t 2 + z t 3) + zx + zx + zx)
          (pi4C12 (z t 1) + pi4C12 zx) (pi4C12 (z t 2) + pi4C12 zx) -
          fC12 (z t 1 + z t 2 + z t 3) (pi4C12 (z t 1)) (pi4C12 (z t 2)) = zx := by
        rw [hs 0, hs 1, hs 2, hs 3,
          show (z t 1 + zx) + (z t 2 + zx) + (z t 3 + zx) = (z t 1 + z t 2 + z t 3) + zx + zx + zx by abel,
          map_add, map_add] at hraw
        linear_combination hraw
      exact chk_c12_d _ _ _ _ hzx hf_diff
  refine ⟨SimpleGraph.Coloring.mk col (fun {t s} hadj => ?_)⟩
  rw [diagGraph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj with ⟨hne, hr | hr⟩
  · exact hrel hne hr
  · exact (hrel hne.symm hr).symm

theorem chromaticNumber_C12_ge_three (m : ℕ) (hm : 3 ≤ m) :
    (diagGraph C12 m).chromaticNumber = 12 ∧ ¬ HasCompleteMapping C12 ∧
      (14 : ℕ∞) ≤ (diagGraph C12 2).chromaticNumber := by
  have hprod : (∏ x : C12, (MonoidHom.id C12) x) ≠ 1 := by decide
  have hno := no_completeMapping_of_prod_hom_ne_one (MonoidHom.id C12) hprod
  have hnot13 : ¬ (diagGraph C12 2).Colorable 13 := by
    have hc : Fintype.card C12 + 1 = 13 := by decide
    rw [← hc]
    exact not_colorable_card_add_one_m2_of_prod_hom_ne_one (MonoidHom.id C12) hprod
  have h14 : (14 : ℕ∞) ≤ (diagGraph C12 2).chromaticNumber :=
    Order.add_one_le_of_lt (not_le.mp (fun hle => hnot13 (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle)))
  have hcol12 : (diagGraph C12 m).Colorable 12 := by
    rcases Nat.even_or_odd m with heven | hodd
    · exact colorable_even_of_four C12 12 colorable_twelve_C12_m4 m heven (by obtain ⟨r, rfl⟩ := heven; omega)
    · have hc : Fintype.card C12 = 12 := by decide
      have hcol := colorable_odd C12 hodd
      rwa [hc] at hcol
  have hge12 : (12 : ℕ∞) ≤ (diagGraph C12 m).chromaticNumber := by
    have hc : Fintype.card C12 = 12 := by decide
    simpa [hc] using card_le_chromaticNumber C12 (by omega)
  exact ⟨le_antisymm hcol12.chromaticNumber_le hge12, hno, h14⟩

end CompleteTheory

export CompleteTheory (
  card_le_chromaticNumber
  chromaticNumber_odd
  hasCompleteMapping_iff_chromaticNumber_two
  hasCompleteMapping_of_odd_card
  chromaticNumber_of_odd_card
  colorable_mul_of_normal
  card_add_two_le_chromaticNumber_m2_of_two_mul_odd
  chromaticNumber_C6_m2
  chromaticNumber_C6_even_ge_four
  chromaticNumber_S3_m2
  chromaticNumber_S3_even_ge_four
  chromaticNumber_C8_m2
  chromaticNumber_C8_ge_three
  chromaticNumber_of_syl2_C8
  C12
  chromaticNumber_C12_ge_three
)

end BaileyCameronPraegerSchneider200710726P83

end
