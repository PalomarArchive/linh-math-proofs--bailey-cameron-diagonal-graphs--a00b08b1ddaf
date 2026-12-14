module

public import BaileyCameron.Statement

@[expose] public section

/-!
# All Even Dimensions `m ≥ 4` for `C₄` and the General `|T| ≡ 2 (mod 4)` Obstruction

Establishes:
1. Theorem 7.6 (`AllEven.foldHom`) as a graph homomorphism `Γ_D(T, n + 3) →g Γ_D(T, n + 1)` for
   every group `T`.
2. `bound_fails_for_every_even`: `χ(Γ_D(C₄, m)) ≤ 5 < 6 = χ(Γ_D(C₄, 2))` for **every** even `m ≥ 4`,
   so for `T = C₄` the bound of Theorem 7.5(b) is attained at no even `m ≥ 4`, and the conjecture
   `χ(Γ_D(G, m)) = |G| + 2` (`arXiv:2101.02451`, Section 6) fails for `G = C₄` and all even `m ≥ 4`
   (`bailey_cameron_fails`).
3. `not_colorable_card_of_two_mul_odd` and `card_lt_chromaticNumber_of_two_mul_odd`: for **every**
   finite group `T` of order `2k` with `k` odd (`|T| ≡ 2 (mod 4)`) and every even `m > 0`,
   `Γ_D(T, m)` is not `|T|`-colourable, hence `χ(Γ_D(T, m)) ≥ |T| + 1` (with `C₆` and `S₃` corollaries).
-/

namespace BaileyCameronPraegerSchneider200710726P83

namespace AllEven

/-! ## The witness table -/

/-- Base-5 packing of a proper 5-colouring of `Γ_D(Z₄, 4)`: the colour of `[a, b, c, d]` is the
base-5 digit number `64 a + 16 b + 4 c + d` of `tblN`. -/
def tblN : ℕ :=
  27999667615316816264247461632387067000582211886755242205811406463193990779284958403733301648761803138260380551532286462857289333986829917782588852960347374530865035329944487927240

/-- The colour of the vertex `[a, b, c, d]` of `Γ_D(Z₄, 4)`. -/
def colF (a b c d : ZMod 4) : ℕ :=
  tblN / 5 ^ (64 * a.val + 16 * b.val + 4 * c.val + d.val) % 5

theorem colF_lt (a b c d : ZMod 4) : colF a b c d < 5 :=
  Nat.mod_lt _ (by norm_num)

/-- Changing the first coordinate changes the colour. -/
theorem chk1 : ∀ a b c d y : ZMod 4, a ≠ y → colF a b c d ≠ colF y b c d := by decide +kernel

/-- Changing the second coordinate changes the colour. -/
theorem chk2 : ∀ a b c d y : ZMod 4, b ≠ y → colF a b c d ≠ colF a y c d := by decide +kernel

/-- Changing the third coordinate changes the colour. -/
theorem chk3 : ∀ a b c d y : ZMod 4, c ≠ y → colF a b c d ≠ colF a b y d := by decide +kernel

/-- Changing the fourth coordinate changes the colour. -/
theorem chk4 : ∀ a b c d y : ZMod 4, d ≠ y → colF a b c d ≠ colF a b c y := by decide +kernel

/-- Translating all four coordinates by the same `x ≠ 0` changes the colour. -/
theorem chk0 : ∀ a b c d x : ZMod 4, x ≠ 0 →
    colF a b c d ≠ colF (x + a) (x + b) (x + c) (x + d) := by decide +kernel

/-- The Cayley table of `Z₄` has no transversal: there are no `b₀, b₁, b₂, b₃` with the cells
`(i, bᵢ)` in distinct columns and on distinct diagonals. -/
theorem no_transversal : ∀ b0 b1 b2 b3 : ZMod 4,
    ¬ (b0 ≠ b1 ∧ b0 ≠ b2 ∧ b0 ≠ b3 ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
       b1 ≠ (1 - 0) + b0 ∧ b2 ≠ (2 - 0) + b0 ∧ b3 ≠ (3 - 0) + b0 ∧
       b2 ≠ (2 - 1) + b1 ∧ b3 ≠ (3 - 1) + b1 ∧ b3 ≠ (3 - 2) + b2) := by
  decide +kernel

/-! ## The group `C₄` -/

/-- The cyclic group of order 4, written multiplicatively. -/
abbrev C4 : Type := Multiplicative (ZMod 4)

/-- `C₄` has no complete mapping: the product of all its elements is not `1`. -/
theorem no_complete_mapping : ¬ HasCompleteMapping C4 := by
  rintro ⟨φ, hφ, hψ⟩
  have h1 : ∏ x : C4, (x * φ x) = ∏ x : C4, x := hψ.prod_comp (fun y => y)
  have h2 : ∏ x : C4, φ x = ∏ x : C4, x := hφ.prod_comp (fun y => y)
  rw [Finset.prod_mul_distrib, h2] at h1
  have h3 : (∏ x : C4, x) = 1 := by simpa using h1
  exact absurd h3 (by decide)

/-! ## Upper bound: `Γ_D(C₄, 4)` is 5-colourable -/

/-- The colouring of `Γ_D(C₄, 4)`. -/
def colV (t : Fin 4 → C4) : Fin 5 :=
  ⟨colF (Multiplicative.toAdd (t 0)) (Multiplicative.toAdd (t 1))
      (Multiplicative.toAdd (t 2)) (Multiplicative.toAdd (t 3)), colF_lt _ _ _ _⟩

theorem colV_ne_of_rel (t s : Fin 4 → C4) (hne : t ≠ s)
    (h : (∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : C4, ∀ i, s i = x * t i)) :
    colV t ≠ colV s := by
  intro hc
  have hv : colF (Multiplicative.toAdd (t 0)) (Multiplicative.toAdd (t 1))
      (Multiplicative.toAdd (t 2)) (Multiplicative.toAdd (t 3)) =
      colF (Multiplicative.toAdd (s 0)) (Multiplicative.toAdd (s 1))
      (Multiplicative.toAdd (s 2)) (Multiplicative.toAdd (s 3)) := congrArg Fin.val hc
  rcases h with ⟨i, hi⟩ | ⟨x, hx⟩
  · have hi' : t i ≠ s i := by
      intro h0
      apply hne
      funext j
      by_cases hj : j = i
      · rw [hj]; exact h0
      · exact hi j hj
    have e0 : (0 : Fin 4) ≠ i → t 0 = s 0 := hi 0
    have e1 : (1 : Fin 4) ≠ i → t 1 = s 1 := hi 1
    have e2 : (2 : Fin 4) ≠ i → t 2 = s 2 := hi 2
    have e3 : (3 : Fin 4) ≠ i → t 3 = s 3 := hi 3
    fin_cases i
    · rw [← e1 (by decide), ← e2 (by decide), ← e3 (by decide)] at hv
      exact chk1 _ _ _ _ _ (fun h => hi' (Multiplicative.toAdd.injective h)) hv
    · rw [← e0 (by decide), ← e2 (by decide), ← e3 (by decide)] at hv
      exact chk2 _ _ _ _ _ (fun h => hi' (Multiplicative.toAdd.injective h)) hv
    · rw [← e0 (by decide), ← e1 (by decide), ← e3 (by decide)] at hv
      exact chk3 _ _ _ _ _ (fun h => hi' (Multiplicative.toAdd.injective h)) hv
    · rw [← e0 (by decide), ← e1 (by decide), ← e2 (by decide)] at hv
      exact chk4 _ _ _ _ _ (fun h => hi' (Multiplicative.toAdd.injective h)) hv
  · have hx1 : Multiplicative.toAdd x ≠ 0 := by
      intro h0
      apply hne
      funext i
      have hx' : x = 1 := Multiplicative.toAdd.injective h0
      rw [hx i, hx', one_mul]
    rw [hx 0, hx 1, hx 2, hx 3] at hv
    simp only [toAdd_mul] at hv
    exact chk0 _ _ _ _ _ hx1 hv

theorem colorable_four : (diagGraph C4 4).Colorable 5 := by
  refine ⟨SimpleGraph.Coloring.mk colV ?_⟩
  intro t s hadj
  rw [diagGraph, SimpleGraph.fromRel_adj] at hadj
  obtain ⟨hne, h | h⟩ := hadj
  · exact colV_ne_of_rel t s hne h
  · exact (colV_ne_of_rel s t hne.symm h).symm

/-! ## Lower bound: `Γ_D(C₄, 2)` is not 5-colourable -/

theorem adj_two_of_rel (u v : Fin 2 → C4) (hne : u ≠ v)
    (h : (∃ i, ∀ j, j ≠ i → u j = v j) ∨ (∃ x : C4, ∀ i, v i = x * u i)) :
    (diagGraph C4 2).Adj u v := by
  rw [diagGraph, SimpleGraph.fromRel_adj]
  exact ⟨hne, Or.inl h⟩

theorem not_colorable_two : ¬ (diagGraph C4 2).Colorable 5 := by
  rintro ⟨C⟩
  -- pigeonhole: some colour class has more than 3 of the 16 vertices
  have hcard : Fintype.card (Fin 5) * 3 < Fintype.card (Fin 2 → C4) := by
    simp
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := C) hcard
  generalize hS : (Finset.univ.filter fun v : Fin 2 → C4 => C v = y) = S at hy
  have hind : ∀ u ∈ S, ∀ v ∈ S, ¬ (diagGraph C4 2).Adj u v := by
    intro u hu v hv hadj
    rw [← hS] at hu hv
    have hu' : C u = y := (Finset.mem_filter.mp hu).2
    have hv' : C v = y := (Finset.mem_filter.mp hv).2
    exact C.valid hadj (hu'.trans hv'.symm)
  -- the first coordinate is injective on the class
  have hinj : Set.InjOn (fun v : Fin 2 → C4 => Multiplicative.toAdd (v 0))
      (S : Set (Fin 2 → C4)) := by
    intro u hu v hv huv
    by_contra hne
    refine hind u hu v hv (adj_two_of_rel u v hne (Or.inl ⟨1, ?_⟩))
    intro j hj
    have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd rfl hj
    rw [hj0]
    exact Multiplicative.toAdd.injective huv
  -- hence onto `Z₄`
  have h4 : Fintype.card (ZMod 4) = 4 := ZMod.card 4
  have himg : S.image (fun v : Fin 2 → C4 => Multiplicative.toAdd (v 0)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle := Finset.card_le_univ (S.image (fun v : Fin 2 → C4 => Multiplicative.toAdd (v 0)))
    rw [Finset.card_image_of_injOn hinj] at hle ⊢
    omega
  have hsurj : ∀ a : ZMod 4, ∃ v ∈ S, Multiplicative.toAdd (v 0) = a := by
    intro a
    have ha : a ∈ S.image (fun v : Fin 2 → C4 => Multiplicative.toAdd (v 0)) := by
      rw [himg]; exact Finset.mem_univ a
    obtain ⟨v, hv, hva⟩ := Finset.mem_image.mp ha
    exact ⟨v, hv, hva⟩
  -- two vertices of the class in different rows lie in different columns and diagonals
  have key : ∀ u ∈ S, ∀ v ∈ S, Multiplicative.toAdd (u 0) ≠ Multiplicative.toAdd (v 0) →
      Multiplicative.toAdd (u 1) ≠ Multiplicative.toAdd (v 1) ∧
      Multiplicative.toAdd (v 1) ≠
        (Multiplicative.toAdd (v 0) - Multiplicative.toAdd (u 0)) + Multiplicative.toAdd (u 1) := by
    intro u hu v hv h01
    have hne : u ≠ v := fun h => h01 (by rw [h])
    constructor
    · intro h1
      refine hind u hu v hv (adj_two_of_rel u v hne (Or.inl ⟨0, ?_⟩))
      intro j hj
      have hj1 : j = 1 := by
        fin_cases j
        · exact absurd rfl hj
        · rfl
      rw [hj1]
      exact Multiplicative.toAdd.injective h1
    · intro h1
      refine hind u hu v hv (adj_two_of_rel u v hne (Or.inr
        ⟨Multiplicative.ofAdd (Multiplicative.toAdd (v 0) - Multiplicative.toAdd (u 0)), ?_⟩))
      intro i
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_ofAdd]
      fin_cases i
      · exact (sub_add_cancel _ _).symm
      · exact h1
  obtain ⟨v0, hv0S, hv0⟩ := hsurj 0
  obtain ⟨v1, hv1S, hv1⟩ := hsurj 1
  obtain ⟨v2, hv2S, hv2⟩ := hsurj 2
  obtain ⟨v3, hv3S, hv3⟩ := hsurj 3
  have k01 := key v0 hv0S v1 hv1S (by rw [hv0, hv1]; decide)
  have k02 := key v0 hv0S v2 hv2S (by rw [hv0, hv2]; decide)
  have k03 := key v0 hv0S v3 hv3S (by rw [hv0, hv3]; decide)
  have k12 := key v1 hv1S v2 hv2S (by rw [hv1, hv2]; decide)
  have k13 := key v1 hv1S v3 hv3S (by rw [hv1, hv3]; decide)
  have k23 := key v2 hv2S v3 hv3S (by rw [hv2, hv3]; decide)
  rw [hv0, hv1] at k01
  rw [hv0, hv2] at k02
  rw [hv0, hv3] at k03
  rw [hv1, hv2] at k12
  rw [hv1, hv3] at k13
  rw [hv2, hv3] at k23
  exact no_transversal (Multiplicative.toAdd (v0 1)) (Multiplicative.toAdd (v1 1))
    (Multiplicative.toAdd (v2 1)) (Multiplicative.toAdd (v3 1))
    ⟨k01.1, k02.1, k03.1, k12.1, k13.1, k23.1, k01.2, k02.2, k03.2, k12.2, k13.2, k23.2⟩

/-! ## The target -/

/-- Negative resolution of the dichotomy in Problem 8.3: the bound `χ(T, m) ≤ χ(T, 2)` of
Theorem 7.5(b) is not always attained. -/
theorem bound_not_always_attained : ¬ BoundAlwaysAttained := by
  intro h
  have heq := h C4 4 (by decide) (by norm_num) no_complete_mapping
  have h5 := colorable_four.chromaticNumber_le
  rw [heq] at h5
  exact not_colorable_two (SimpleGraph.chromaticNumber_le_iff_colorable.mp h5)

/-! ## Theorem 7.6 Homomorphism and All Even `m ≥ 4`

* Theorem 7.6 of the paper as a graph homomorphism `Γ_D(T, n+3) → Γ_D(T, n+1)` for every group `T`.
* `χ(Γ_D(C₄, m)) ≤ 5` for every even `m ≥ 4`, while `χ(Γ_D(C₄, 2)) = 6`: for `T = C₄` the bound of
  Theorem 7.5(b) is attained for no even `m ≥ 4`.
-/

/-- The map of Theorem 7.6: `[t₁, …, t_{n+3}] ↦ [t₁ t₂⁻¹ t₃, t₄, …, t_{n+3}]`. -/
def fold {T : Type} [Group T] {n : ℕ} (t : Fin (n + 3) → T) : Fin (n + 1) → T :=
  Fin.cons (t 0 * (t 1)⁻¹ * t 2) (fun k : Fin n => t (k.addNat 3))

theorem fold_zero {T : Type} [Group T] {n : ℕ} (t : Fin (n + 3) → T) :
    fold t 0 = t 0 * (t 1)⁻¹ * t 2 := rfl

theorem fold_succ {T : Type} [Group T] {n : ℕ} (t : Fin (n + 3) → T) (k : Fin n) :
    fold t k.succ = t (k.addNat 3) := rfl

theorem three_cases {n : ℕ} (i : Fin (n + 3)) (h3 : i.val < 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨iv, hiv⟩
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
  simp only at h3
  omega

theorem fin3_ne (n : ℕ) :
    (0 : Fin (n + 3)) ≠ 1 ∧ (0 : Fin (n + 3)) ≠ 2 ∧ (1 : Fin (n + 3)) ≠ 2 := by
  have h2 : 2 % (n + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  simp [Fin.ext_iff, h2]

/-- The map `fold` sends distinct related tuples to distinct related tuples. -/
theorem fold_rel {T : Type} [Group T] {n : ℕ} (t s : Fin (n + 3) → T) (hne : t ≠ s)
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
    · -- the changed coordinate is one of the first three
      have hrest : ∀ k : Fin n, t (k.addNat 3) = s (k.addNat 3) := by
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
    · -- the changed coordinate is `k0 + 3`
      have hk0 : i.val - 3 < n := by omega
      have hik : i = (⟨i.val - 3, hk0⟩ : Fin n).addNat 3 := by
        apply Fin.ext
        simp
        omega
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
      intro h1
      apply hne
      funext i
      rw [hx i, h1, one_mul]
    have hfs : ∀ j, fold s j = x * fold t j := by
      intro j
      induction j using Fin.cases with
      | zero =>
        rw [fold_zero, fold_zero, hx 0, hx 1, hx 2]
        group
      | succ k => rw [fold_succ, fold_succ, hx]
    refine ⟨fun hf => hx1 ?_, Or.inr ⟨x, hfs⟩⟩
    have := hfs 0
    rw [← hf] at this
    exact mul_eq_right.mp this.symm

/-- Theorem 7.6 as a graph homomorphism `Γ_D(T, n+3) → Γ_D(T, n+1)`. -/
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

/-- `χ(Γ_D(T, n+3)) ≤ χ(Γ_D(T, n+1))` for every group `T` (consequence of Theorem 7.6). -/
theorem chromaticNumber_fold_le (T : Type) [Group T] (n : ℕ) :
    (diagGraph T (n + 3)).chromaticNumber ≤ (diagGraph T (n + 1)).chromaticNumber :=
  SimpleGraph.chromaticNumber_le_of_forall_imp (fun k hk => colorable_fold T n k hk)

theorem colorable_even_of_four (T : Type) [Group T] (c : ℕ) (h4 : (diagGraph T 4).Colorable c)
    (k : ℕ) : (diagGraph T (2 * k + 4)).Colorable c := by
  induction k with
  | zero => exact h4
  | succ k ih =>
    have e : 2 * (k + 1) + 4 = (2 * k + 3) + 3 := by ring
    rw [e]
    exact colorable_fold T (2 * k + 3) c ih

/-- `Γ_D(C₄, m)` is 5-colourable for every even `m ≥ 4`. -/
theorem colorable_five_of_even (m : ℕ) (hm : Even m) (h4 : 4 ≤ m) :
    (diagGraph C4 m).Colorable 5 := by
  obtain ⟨r, hr⟩ := hm
  have e : m = 2 * (r - 2) + 4 := by omega
  rw [e]
  exact colorable_even_of_four C4 5 colorable_four (r - 2)

/-- Base-6 packing of a proper 6-colouring of `Γ_D(Z₄, 2)`: the colour of `[a, b]` is the base-6
digit number `4 a + b`. -/
def tblN2 : ℕ := 910811544486

def colF2 (a b : ZMod 4) : ℕ := tblN2 / 6 ^ (4 * a.val + b.val) % 6

theorem colF2_lt (a b : ZMod 4) : colF2 a b < 6 := Nat.mod_lt _ (by norm_num)

theorem chk2_1 : ∀ a b y : ZMod 4, a ≠ y → colF2 a b ≠ colF2 y b := by decide +kernel

theorem chk2_2 : ∀ a b y : ZMod 4, b ≠ y → colF2 a b ≠ colF2 a y := by decide +kernel

theorem chk2_0 : ∀ a b x : ZMod 4, x ≠ 0 → colF2 a b ≠ colF2 (x + a) (x + b) := by decide +kernel

def colV2 (t : Fin 2 → C4) : Fin 6 :=
  ⟨colF2 (Multiplicative.toAdd (t 0)) (Multiplicative.toAdd (t 1)), colF2_lt _ _⟩

theorem colV2_ne_of_rel (t s : Fin 2 → C4) (hne : t ≠ s)
    (h : (∃ i, ∀ j, j ≠ i → t j = s j) ∨ (∃ x : C4, ∀ i, s i = x * t i)) :
    colV2 t ≠ colV2 s := by
  intro hc
  have hv : colF2 (Multiplicative.toAdd (t 0)) (Multiplicative.toAdd (t 1)) =
      colF2 (Multiplicative.toAdd (s 0)) (Multiplicative.toAdd (s 1)) := congrArg Fin.val hc
  rcases h with ⟨i, hi⟩ | ⟨x, hx⟩
  · have hi' : t i ≠ s i := by
      intro h0
      apply hne
      funext j
      by_cases hj : j = i
      · rw [hj]; exact h0
      · exact hi j hj
    have e0 : (0 : Fin 2) ≠ i → t 0 = s 0 := hi 0
    have e1 : (1 : Fin 2) ≠ i → t 1 = s 1 := hi 1
    fin_cases i
    · rw [← e1 (by decide)] at hv
      exact chk2_1 _ _ _ (fun h => hi' (Multiplicative.toAdd.injective h)) hv
    · rw [← e0 (by decide)] at hv
      exact chk2_2 _ _ _ (fun h => hi' (Multiplicative.toAdd.injective h)) hv
  · have hx1 : Multiplicative.toAdd x ≠ 0 := by
      intro h0
      apply hne
      funext i
      have hx' : x = 1 := Multiplicative.toAdd.injective h0
      rw [hx i, hx', one_mul]
    rw [hx 0, hx 1] at hv
    simp only [toAdd_mul] at hv
    exact chk2_0 _ _ _ hx1 hv

theorem colorable_two_six : (diagGraph C4 2).Colorable 6 := by
  refine ⟨SimpleGraph.Coloring.mk colV2 ?_⟩
  intro t s hadj
  rw [diagGraph, SimpleGraph.fromRel_adj] at hadj
  obtain ⟨hne, h | h⟩ := hadj
  · exact colV2_ne_of_rel t s hne h
  · exact (colV2_ne_of_rel s t hne.symm h).symm

/-- `χ(Γ_D(C₄, 2)) = 6` (the complement of the Shrikhande graph; value printed in the paper). -/
theorem chromaticNumber_two : (diagGraph C4 2).chromaticNumber = 6 := by
  apply le_antisymm
  · exact colorable_two_six.chromaticNumber_le
  · have h : ¬ (diagGraph C4 2).chromaticNumber ≤ (5 : ℕ) := fun h =>
      not_colorable_two (SimpleGraph.chromaticNumber_le_iff_colorable.mp h)
    have h' := not_le.mp h
    exact Order.add_one_le_of_lt h'

/-- `χ(Γ_D(C₄, m)) ≤ 5` for every even `m ≥ 4`. -/
theorem chromaticNumber_le_five_of_even (m : ℕ) (hm : Even m) (h4 : 4 ≤ m) :
    (diagGraph C4 m).chromaticNumber ≤ 5 :=
  (colorable_five_of_even m hm h4).chromaticNumber_le

/-- For `T = C₄` the bound of Theorem 7.5(b) is attained for no even `m ≥ 4`. -/
theorem bound_fails_for_every_even (m : ℕ) (hm : Even m) (h4 : 4 ≤ m) :
    (diagGraph C4 m).chromaticNumber < (diagGraph C4 2).chromaticNumber := by
  rw [chromaticNumber_two]
  exact lt_of_le_of_lt (chromaticNumber_le_five_of_even m hm h4) (by norm_num)

/-- The literal Bailey–Cameron conjecture `χ(Γ_D(G, m)) = |G| + 2` (`arXiv:2101.02451`, end of
Section 6) fails for `G = C₄` and every even `m ≥ 4`. -/
theorem bailey_cameron_fails (m : ℕ) (hm : Even m) (h4 : 4 ≤ m) :
    (diagGraph C4 m).chromaticNumber ≠ (Nat.card C4 + 2 : ℕ) := by
  have hc : Nat.card C4 = 4 := by simp [C4]
  rw [hc]
  intro h
  have h5 := chromaticNumber_le_five_of_even m hm h4
  rw [h] at h5
  exact absurd h5 (by norm_num)

/-! ## Groups of Order `2k` (`k` Odd): Dimension-Free Lower Bound `χ(Γ_D(T, m)) ≥ |T| + 1`

If `T` has a sign character (a homomorphism onto `{±1}`) and `|T| = 2k` with `k` odd, then for every even
`m > 0` the graph `Γ_D(T, m)` is not `|T|`-colourable. Proof: for a colour class `S` (one point on every
line) and `u ⊆ {1..m}` put `W(u) = Σ_{t∈S} ∏_{j∈u} e(t_j)`. Double counting along a coordinate line
(`u ≠ univ`) or along a diagonal line (`u = univ`, `m` even) gives `W(u) = 0` for `u ≠ ∅`, and
`|T|·W(∅) = |T|^m`. Summing over `u`, `W(∅) = Σ_{t∈S} ∏_j (1 + e(t_j))` is divisible by `2^m`,
so `2 ∣ k^m`. -/

theorem adj_update {T : Type} [Group T] {m : ℕ} (t : Fin m → T) (i : Fin m) (x y : T)
    (hxy : x ≠ y) :
    (diagGraph T m).Adj (Function.update t i x) (Function.update t i y) := by
  rw [diagGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => hxy ?_, Or.inl (Or.inl ⟨i, fun j hj => ?_⟩)⟩
  · have := congrFun h i
    simpa using this
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]

theorem adj_smul {T : Type} [Group T] {m : ℕ} (t : Fin m → T) (hm : 0 < m) (x y : T)
    (hxy : x ≠ y) :
    (diagGraph T m).Adj (fun j => x * t j) (fun j => y * t j) := by
  rw [diagGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => hxy ?_, Or.inl (Or.inr ⟨y * x⁻¹, fun j => ?_⟩)⟩
  · have := congrFun h ⟨0, hm⟩
    exact mul_right_cancel this
  · simp [mul_assoc]

/-- A proper colouring with `|T|` colours uses each colour exactly once on every line. -/
theorem line_sum {T : Type} [Group T] [Fintype T] {m : ℕ}
    (C : (diagGraph T m).Coloring (Fin (Fintype.card T))) (c0 : Fin (Fintype.card T))
    (L : T → (Fin m → T)) (hL : ∀ x y, x ≠ y → (diagGraph T m).Adj (L x) (L y)) :
    ∑ x : T, (if C (L x) = c0 then (1 : ℤ) else 0) = 1 := by
  have hinj : Function.Injective (fun x => C (L x)) := by
    intro x y hxy
    by_contra hne
    exact C.valid (hL x y hne) hxy
  have hbij : Function.Bijective (fun x => C (L x)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩
  have h := hbij.sum_comp (fun y => if y = c0 then (1 : ℤ) else 0)
  rw [h]
  simp

/-- Double counting along the lines of direction `i`. -/
theorem dc_update {T : Type} [Group T] [Fintype T] {m : ℕ}
    (ind g : (Fin m → T) → ℤ) (i : Fin m)
    (hind : ∀ t : Fin m → T, ∑ x : T, ind (Function.update t i x) = 1)
    (hg : ∀ (t : Fin m → T) (x : T), g (Function.update t i x) = g t) :
    (Fintype.card T : ℤ) * ∑ t, ind t * g t = ∑ t, g t := by
  have he : Function.Involutive
      (fun p : (Fin m → T) × T => (Function.update p.1 i p.2, p.1 i)) := by
    intro p
    simp
  have h1 := Equiv.sum_comp (he.toPerm) (fun p : (Fin m → T) × T => ind p.1 * g p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  simp only [Function.Involutive.coe_toPerm, hg] at h1
  have h2 : ∀ t : Fin m → T, ∑ x : T, ind (Function.update t i x) * g t = g t := by
    intro t
    rw [← Finset.sum_mul, hind, one_mul]
  simp only [h2] at h1
  rw [h1]
  simp [Finset.mul_sum]

/-- Double counting along the diagonal lines. -/
theorem dc_smul {T : Type} [Group T] [Fintype T] {m : ℕ}
    (ind g : (Fin m → T) → ℤ)
    (hind : ∀ t : Fin m → T, ∑ x : T, ind (fun j => x * t j) = 1)
    (hg : ∀ (t : Fin m → T) (x : T), g (fun j => x * t j) = g t) :
    (Fintype.card T : ℤ) * ∑ t, ind t * g t = ∑ t, g t := by
  have he : Function.Involutive
      (fun p : (Fin m → T) × T => ((fun j => p.2 * p.1 j), p.2⁻¹)) := by
    intro p
    simp
  have h1 := Equiv.sum_comp (he.toPerm) (fun p : (Fin m → T) × T => ind p.1 * g p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  simp only [Function.Involutive.coe_toPerm, hg] at h1
  have h2 : ∀ t : Fin m → T, ∑ x : T, ind (fun j => x * t j) * g t = g t := by
    intro t
    rw [← Finset.sum_mul, hind, one_mul]
  simp only [h2] at h1
  rw [h1]
  simp [Finset.mul_sum]

/-- With a sign character: A group of order `2k`, `k` odd, with a sign character `e` of zero sum: for every even
`m > 0` the diagonal graph `Γ_D(T, m)` is not `|T|`-colourable. -/
theorem not_colorable_card {T : Type} [Group T] [Fintype T] {m : ℕ}
    (e : T → ℤ) (he_mul : ∀ x y, e (x * y) = e x * e y)
    (he_sq : ∀ x, e x = 1 ∨ e x = -1) (he_sum : ∑ x : T, e x = 0)
    (k : ℕ) (hk : Odd k) (hcard : Fintype.card T = 2 * k) (hm : Even m) (hm0 : 0 < m) :
    ¬ (diagGraph T m).Colorable (Fintype.card T) := by
  classical
  rintro ⟨C⟩
  have hn : 0 < Fintype.card T := by
    rw [hcard]; obtain ⟨r, hr⟩ := hk; omega
  have hnZ : (Fintype.card T : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨ind, hind⟩ : ∃ ind : (Fin m → T) → ℤ,
      ∀ t, ind t = if C t = (⟨0, hn⟩ : Fin (Fintype.card T)) then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hline_i : ∀ (i : Fin m) (t : Fin m → T), ∑ x : T, ind (Function.update t i x) = 1 := by
    intro i t
    simp only [hind]
    exact line_sum C _ (fun x => Function.update t i x) (fun x y h => adj_update t i x y h)
  have hline_0 : ∀ t : Fin m → T, ∑ x : T, ind (fun j => x * t j) = 1 := by
    intro t
    simp only [hind]
    exact line_sum C _ (fun x => fun j => x * t j) (fun x y h => adj_smul t hm0 x y h)
  have hZ : ∀ u : Finset (Fin m), u.Nonempty → ∑ t : Fin m → T, ∏ j ∈ u, e (t j) = 0 := by
    rintro u ⟨j0, hj0⟩
    have h1 : ∀ t : Fin m → T,
        ∏ j ∈ u, e (t j) = ∏ j, (if j ∈ u then e (t j) else 1) := by
      intro t
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    simp only [h1]
    have h2 := Fintype.prod_sum (fun (j : Fin m) (x : T) => if j ∈ u then e x else (1 : ℤ))
    rw [← h2]
    exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0, he_sum])
  have hW0 : ∀ u : Finset (Fin m), u.Nonempty → ∑ t, ind t * ∏ j ∈ u, e (t j) = 0 := by
    intro u hu
    have key : (Fintype.card T : ℤ) * ∑ t, ind t * ∏ j ∈ u, e (t j) = 0 := by
      by_cases huniv : u = Finset.univ
      · rw [dc_smul ind (fun t => ∏ j ∈ u, e (t j)) hline_0 ?_, hZ u hu]
        intro t x
        subst huniv
        simp only [he_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        have hx : e x ^ m = 1 := by
          rcases he_sq x with h | h
          · rw [h, one_pow]
          · rw [h, hm.neg_one_pow]
        rw [hx, one_mul]
      · obtain ⟨i, hi⟩ : ∃ i, i ∉ u := by
          by_contra h
          push Not at h
          exact huniv (Finset.eq_univ_iff_forall.mpr h)
        rw [dc_update ind (fun t => ∏ j ∈ u, e (t j)) i (hline_i i) ?_, hZ u hu]
        intro t x
        refine Finset.prod_congr rfl (fun j hj => ?_)
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h hnZ
    · exact h
  have hWe : (Fintype.card T : ℤ) * ∑ t, ind t = (Fintype.card T : ℤ) ^ m := by
    have := dc_update ind (fun _ => (1 : ℤ)) ⟨0, hm0⟩ (hline_i ⟨0, hm0⟩) (fun _ _ => rfl)
    simpa using this
  have hsum : ∑ t, ind t * ∏ j, (1 + e (t j)) = ∑ t, ind t := by
    have h1 : ∀ t : Fin m → T, ind t * ∏ j, (1 + e (t j)) =
        ∑ u ∈ (Finset.univ : Finset (Fin m)).powerset, ind t * ∏ j ∈ u, e (t j) := by
      intro t
      rw [Finset.prod_one_add, Finset.mul_sum]
    simp only [h1]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
    · simp
    · intro u _ hu
      exact hW0 u (Finset.nonempty_iff_ne_empty.mpr hu)
    · intro h
      exact absurd (Finset.empty_mem_powerset _) h
  have hdvd : (2 : ℤ) ^ m ∣ ∑ t, ind t := by
    rw [← hsum]
    refine Finset.dvd_sum (fun t _ => Dvd.dvd.mul_left ?_ _)
    have h2 : (2 : ℤ) ^ m = ∏ _j : Fin m, (2 : ℤ) := by simp
    rw [h2]
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => ?_)
    rcases he_sq (t j) with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, hcard] at hWe
  push_cast at hWe
  have h3 : (2 : ℤ) ^ m * (2 * (k : ℤ) * q) = 2 ^ m * (k : ℤ) ^ m := by
    rw [mul_pow] at hWe
    linarith
  have h4 : 2 * (k : ℤ) * q = (k : ℤ) ^ m := mul_left_cancel₀ (pow_ne_zero m two_ne_zero) h3
  have hodd : Odd ((k : ℤ) ^ m) := (by exact_mod_cast hk : Odd (k : ℤ)).pow
  exact (Int.not_even_iff_odd.mpr hodd) ⟨(k : ℤ) * q, by rw [← h4]; ring⟩

/-- Lower bound for a group with a homomorphism onto `{±1}`. -/
theorem not_colorable_card_of_hom {T : Type} [Group T] [Fintype T] {m : ℕ}
    (φ : T →* ℤˣ) (z : T) (hz : φ z = -1)
    (k : ℕ) (hk : Odd k) (hcard : Fintype.card T = 2 * k) (hm : Even m) (hm0 : 0 < m) :
    ¬ (diagGraph T m).Colorable (Fintype.card T) := by
  refine not_colorable_card (fun x => ((φ x : ℤˣ) : ℤ)) ?_ ?_ ?_ k hk hcard hm hm0
  · intro x y
    simp [map_mul]
  · intro x
    rcases Int.units_eq_one_or (φ x) with h | h
    · left; simp [h]
    · right; simp [h]
  · have h : ∑ x : T, ((φ (z * x) : ℤˣ) : ℤ) = ∑ x : T, ((φ x : ℤˣ) : ℤ) :=
      Equiv.sum_comp (Equiv.mulLeft z) (fun x : T => ((φ x : ℤˣ) : ℤ))
    simp only [map_mul, hz, Units.val_neg, neg_mul, one_mul, Finset.sum_neg_distrib] at h
    linarith

/-- `Γ_D(C₆, m)` is not 6-colourable for even `m > 0`: `χ(Γ_D(C₆, m)) ≥ 7`. -/
theorem c6_not_six_colorable (m : ℕ) (hm : Even m) (hm0 : 0 < m) :
    ¬ (diagGraph (Multiplicative (ZMod 6)) m).Colorable 6 := by
  have h := not_colorable_card (T := Multiplicative (ZMod 6)) (m := m)
    (fun x => if (Multiplicative.toAdd x).val % 2 = 0 then 1 else -1)
    (by decide) (by decide) (by decide) 3 (by decide) (by simp) hm hm0
  simpa using h

/-- `Γ_D(S₃, m)` is not 6-colourable for even `m > 0`: `χ(Γ_D(S₃, m)) ≥ 7`. -/
theorem s3_not_six_colorable (m : ℕ) (hm : Even m) (hm0 : 0 < m) :
    ¬ (diagGraph (Equiv.Perm (Fin 3)) m).Colorable 6 := by
  have h6 : Nat.factorial 3 = 6 := by decide
  have h := not_colorable_card_of_hom (T := Equiv.Perm (Fin 3)) (m := m)
    Equiv.Perm.sign (Equiv.swap 0 1) (Equiv.Perm.sign_swap (by decide)) 3 (by decide)
    (by rw [Fintype.card_perm, Fintype.card_fin, h6]) hm hm0
  rw [Fintype.card_perm, Fintype.card_fin, h6] at h
  exact h

/-- **Order `2 (mod 4)` Lower Bound.** For every finite group `T` of order `2k` with `k` odd and every
even `m > 0`, the diagonal graph `Γ_D(T, m)` is not `|T|`-colourable, i.e. `χ(Γ_D(T, m)) ≥ |T| + 1`.
The sign character is the sign of the left regular representation: an involution `z` (Cauchy) acts as a
fixed-point-free involution on `2k` points, an odd permutation. -/
theorem not_colorable_card_of_two_mul_odd {T : Type} [Group T] [Fintype T] {m : ℕ}
    (k : ℕ) (hk : Odd k) (hcard : Fintype.card T = 2 * k) (hm : Even m) (hm0 : 0 < m) :
    ¬ (diagGraph T m).Colorable (Fintype.card T) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card 2 (by rw [hcard]; exact dvd_mul_right 2 k)
  have hz2 : z ^ 2 = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
  have hz1 : z ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hz
    exact absurd hz (by decide)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : T →* Equiv.Perm T, ∀ g x, ψ g x = g * x :=
    ⟨MulAction.toPermHom T T, fun g x => rfl⟩
  have hσ2 : ψ z ^ 2 = 1 := by rw [← map_pow, hz2, map_one]
  have hsupp : (ψ z).support = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro x
    rw [Equiv.Perm.mem_support, hψ]
    intro h
    exact hz1 (mul_right_cancel (h.trans (one_mul x).symm))
  have hct := Equiv.Perm.cycleType_of_pow_prime_eq_one (p := 2) hσ2
  have hsum := Equiv.Perm.sum_cycleType (ψ z)
  rw [hsupp, Finset.card_univ, hcard, hct, Multiset.sum_replicate, smul_eq_mul] at hsum
  have hc : (ψ z).cycleType.card = k := by omega
  have hsign : Equiv.Perm.sign (ψ z) = -1 := by
    rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType, hsupp, Finset.card_univ, hcard, hc]
    have hodd : Odd (2 * k + k) := by
      obtain ⟨r, hr⟩ := hk
      exact ⟨3 * r + 1, by omega⟩
    exact hodd.neg_one_pow
  exact not_colorable_card_of_hom (Equiv.Perm.sign.comp ψ) z hsign k hk hcard hm hm0

/-- In terms of the chromatic number: `|T| < χ(Γ_D(T, m))` for `|T| = 2k`, `k` odd, `m > 0` even. -/
theorem card_lt_chromaticNumber_of_two_mul_odd {T : Type} [Group T] [Fintype T] {m : ℕ}
    (k : ℕ) (hk : Odd k) (hcard : Fintype.card T = 2 * k) (hm : Even m) (hm0 : 0 < m) :
    (Fintype.card T : ℕ∞) < (diagGraph T m).chromaticNumber := by
  have h := not_colorable_card_of_two_mul_odd (T := T) (m := m) k hk hcard hm hm0
  exact not_le.mp (fun hle => h (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle))

end AllEven

export AllEven (fold foldHom chromaticNumber_fold_le colorable_five_of_even
  chromaticNumber_two chromaticNumber_le_five_of_even bound_fails_for_every_even
  bailey_cameron_fails c6_not_six_colorable s3_not_six_colorable
  not_colorable_card_of_two_mul_odd card_lt_chromaticNumber_of_two_mul_odd)

end BaileyCameronPraegerSchneider200710726P83

end
