module

@[expose] public section

/-!
# Resolving the Dichotomy in Problem 8.3 (Bailey–Cameron–Praeger–Schneider, Zero-Import Lean 4)
* Sources: *Trans. Amer. Math. Soc.* 375 (2022), 5259–5311 (Problem 8.3, p. 5306);
  R. A. Bailey & P. J. Cameron, *J. Ramanujan Math. Soc.* 36 (2021), 353–361 (Section 6).
* Witness: `T = C₄` (`Fin 4` under modular `+`) has no complete mapping, yet at `m = 4`,
  `χ(Γ_D(C₄, 4)) ≤ 5 < 6 ≤ χ(Γ_D(C₄, 2))`, strictly improving the Theorem 7.5(b) bound.
-/
abbrev C4 := Fin 4
abbrev V2 := C4 × C4
abbrev V4 := C4 × C4 × C4 × C4

def p4 {α : Type} (w x y z : α) : C4 → α | ⟨0,_⟩ => w | ⟨1,_⟩ => x | ⟨2,_⟩ => y | _ => z
def all4 (f : C4 → Bool) : Bool := (f 0 && f 1) && (f 2 && f 3)
def all5 (f : Fin 5 → Bool) : Bool := ((f 0 && f 1) && (f 2 && f 3)) && f 4

theorem of_all4 {f : C4 → Bool} (h : all4 f = true) : ∀ x : C4, f x = true
  | ⟨0,_⟩ => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1 | ⟨1,_⟩ => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  | ⟨2,_⟩ => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1 | ⟨3,_⟩ => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2
theorem of_all5 {f : Fin 5 → Bool} (h : all5 f = true) : ∀ x : Fin 5, f x = true
  | ⟨0,_⟩ => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1
  | ⟨1,_⟩ => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2
  | ⟨2,_⟩ => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2).1
  | ⟨3,_⟩ => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2).2
  | ⟨4,_⟩ => (Bool.and_eq_true_iff.mp h).2
/-- Complete mappings (Definition 7.3) and diagonal graphs `Γ_D(C₄, 2)`, `Γ_D(C₄, 4)` (Section 7.1). -/
def Bijective (f : C4 → C4) : Prop := (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)
def HasCompleteMapping : Prop := ∃ φ : C4 → C4, Bijective φ ∧ Bijective (fun x => x + φ x)
def diagAdj2 (u v : V2) : Prop := u ≠ v ∧ (u.2 = v.2 ∨ u.1 = v.1 ∨ ∃ x : C4, v = (x + u.1, x + u.2))
def diagAdj4 (u v : V4) : Prop := u ≠ v ∧ ((u.2.1 = v.2.1 ∧ u.2.2.1 = v.2.2.1 ∧ u.2.2.2 = v.2.2.2) ∨
  (u.1 = v.1 ∧ u.2.2.1 = v.2.2.1 ∧ u.2.2.2 = v.2.2.2) ∨ (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2.2 = v.2.2.2) ∨
  (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2.1 = v.2.2.1) ∨ ∃ x : C4, v = (x + u.1, x + u.2.1, x + u.2.2.1, x + u.2.2.2))
def IsColorable {V : Type} (adj : V → V → Prop) (k : Nat) : Prop := ∃ col : V → Fin k, ∀ u v : V, adj u v → col u ≠ col v
/-- (a) `C₄` has no complete mapping (all `4⁴ = 256` maps `φ : C₄ → C₄` checked). -/
def bijB (f : C4 → C4) : Bool := f 0 != f 1 && f 0 != f 2 && f 0 != f 3 && f 1 != f 2 && f 1 != f 3 && f 2 != f 3
theorem no_cm_chk : all4 (fun a => all4 fun b => all4 fun c => all4 fun d => !(bijB (p4 a b c d) && bijB fun x => x + p4 a b c d x)) = true := by decide
theorem c4_no_complete_mapping : ¬ HasCompleteMapping := fun ⟨φ, hφ, hψ⟩ => by
  have eta : φ = p4 (φ 0) (φ 1) (φ 2) (φ 3) := by funext ⟨x, hx⟩; match x, hx with | 0,_ => rfl | 1,_ => rfl | 2,_ => rfl | 3,_ => rfl
  have jb {f : C4 → C4} (hf : Bijective f) : bijB f = true := by
    have ne (i j : C4) (h : i ≠ j) := bne_iff_ne.mpr (mt (hf.1 i j) h)
    simp [bijB, ne 0 1 (by decide), ne 0 2 (by decide), ne 0 3 (by decide), ne 1 2 (by decide), ne 1 3 (by decide), ne 2 3 (by decide)]
  have h := of_all4 (of_all4 (of_all4 (of_all4 no_cm_chk (φ 0)) (φ 1)) (φ 2)) (φ 3); rw [← eta, jb hφ, jb hψ] at h; cases h
/-- (b) `Γ_D(C₄, 2)` is not 5-colorable: each row is a 4-clique so misses ≤ 1 color; hence a 5th
color `c` hits all 4 rows, forming an impossible `C₄` Cayley-table transversal. -/
def pick5 (a b c d : Fin 5) : Fin 5 :=
  if 0 != a && 0 != b && 0 != c && 0 != d then 0 else if 1 != a && 1 != b && 1 != c && 1 != d then 1
  else if 2 != a && 2 != b && 2 != c && 2 != d then 2 else if 3 != a && 3 != b && 3 != c && 3 != d then 3 else 4
theorem fifth_chk : all5 (fun a => all5 fun b => all5 fun c => all5 fun d => let k := pick5 a b c d; (k != a && k != b) && (k != c && k != d)) = true := by decide
theorem hit_chk : all5 (fun a => all5 fun b => all5 fun c => all5 fun d => all5 fun k =>
    !(a != b && a != c && a != d && b != c && b != d && c != d && k != pick5 a b c d) || ((a == k || b == k) || (c == k || d == k))) = true := by decide
theorem no_trans_chk : all4 (fun b0 => all4 fun b1 => all4 fun b2 => all4 fun b3 =>
    !(b0 != b1 && b0 != b2 && b0 != b3 && b1 != b2 && b1 != b3 && b2 != b3 &&
      b1 != 1+b0 && b2 != 2+b0 && b3 != 3+b0 && b2 != 1+b1 && b3 != 2+b1 && b3 != 1+b2)) = true := by decide

theorem c4_m2_not_5_colorable : ¬ IsColorable diagAdj2 5 := fun ⟨col, hcol⟩ => by
  let rm (r : C4) := pick5 (col (r,0)) (col (r,1)) (col (r,2)) (col (r,3)); let c := pick5 (rm 0) (rm 1) (rm 2) (rm 3)
  have hf := of_all5 (of_all5 (of_all5 (of_all5 fifth_chk (rm 0)) (rm 1)) (rm 2)) (rm 3)
  have rowHit (r : C4) (hm : (c != rm r) = true) : ∃ b : C4, col (r, b) = c := by
    have mk (i j : C4) (h : i ≠ j) := bne_iff_ne.mpr (hcol (r,i) (r,j) ⟨fun e => h (Prod.mk.inj e).2, .inr (.inl rfl)⟩)
    have hr := of_all5 (of_all5 (of_all5 (of_all5 (of_all5 hit_chk (col (r,0))) (col (r,1))) (col (r,2))) (col (r,3))) c
    rw [mk 0 1 (by decide), mk 0 2 (by decide), mk 0 3 (by decide), mk 1 2 (by decide), mk 1 3 (by decide), mk 2 3 (by decide), hm] at hr
    exact match Bool.or_eq_true_iff.mp hr with
      | .inl hpre => nomatch hpre
      | .inr hor => match Bool.or_eq_true_iff.mp hor with
        | .inl h01 => match Bool.or_eq_true_iff.mp h01 with | .inl e => ⟨0, eq_of_beq e⟩ | .inr e => ⟨1, eq_of_beq e⟩
        | .inr h23 => match Bool.or_eq_true_iff.mp h23 with | .inl e => ⟨2, eq_of_beq e⟩ | .inr e => ⟨3, eq_of_beq e⟩
  obtain ⟨b0, e0⟩ := rowHit 0 (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1).1
  obtain ⟨b1, e1⟩ := rowHit 1 (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1).2
  obtain ⟨b2, e2⟩ := rowHit 2 (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).2).1
  obtain ⟨b3, e3⟩ := rowHit 3 (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).2).2
  have hc := of_all4 (of_all4 (of_all4 (of_all4 no_trans_chk b0) b1) b2) b3
  have cN (r s : C4) (hr : r ≠ s) (br bs : C4) (er : col (r,br)=c) (es : col (s,bs)=c) : (br != bs) = true := bne_iff_ne.mpr fun h => hcol (r,br) (s,bs) ⟨fun e => hr (Prod.mk.inj e).1, .inl h⟩ (er.trans es.symm)
  have dN (r s d : C4) (hr : r ≠ s) (hd : s = d + r) (br bs : C4) (er : col (r,br)=c) (es : col (s,bs)=c) : (bs != d + br) = true := bne_iff_ne.mpr fun h => hcol (r,br) (s,bs) ⟨fun e => hr (Prod.mk.inj e).1, .inr (.inr ⟨d, Prod.ext hd h⟩)⟩ (er.trans es.symm)
  rw [cN 0 1 (by decide) b0 b1 e0 e1, cN 0 2 (by decide) b0 b2 e0 e2, cN 0 3 (by decide) b0 b3 e0 e3, cN 1 2 (by decide) b1 b2 e1 e2, cN 1 3 (by decide) b1 b3 e1 e3, cN 2 3 (by decide) b2 b3 e2 e3,
      dN 0 1 1 (by decide) (by decide) b0 b1 e0 e1, dN 0 2 2 (by decide) (by decide) b0 b2 e0 e2, dN 0 3 3 (by decide) (by decide) b0 b3 e0 e3, dN 1 2 1 (by decide) (by decide) b1 b2 e1 e2, dN 1 3 2 (by decide) (by decide) b1 b3 e1 e3, dN 2 3 1 (by decide) (by decide) b2 b3 e2 e3] at hc; cases hc
/-- (c) Explicit 256-entry proper 5-coloring of `Γ_D(C₄, 4)` (16 hex rows `(a,b)` × 16 cols `(c,d)`). -/
def row4 : C4 → C4 → Nat := p4
  (p4 0x0342312042032031 0x3214204114324120 0x4130130230410213 0x2401421301241342)
  (p4 0x3410430210340243 0x4021021321401302 0x2304314004234031 0x1243203143123120)
  (p4 0x1204203104123120 0x0143342043012034 0x3421021321341302 0x4032130432400413)
  (p4 0x4123021423411402 0x2430130230240213 0x1042243142103124 0x0314312014032031)
def sh4 : C4 → C4 → Nat := p4 (p4 60 56 52 48) (p4 44 40 36 32) (p4 28 24 20 16) (p4 12 8 4 0)
def raw4 (u : V4) : Nat := ((row4 u.1 u.2.1) >>> sh4 u.2.2.1 u.2.2.2) &&& 15
theorem raw4_lt : all4 (fun a => all4 fun b => all4 fun c => all4 fun d => decide (raw4 (a,b,c,d) < 5)) = true := by decide
def w4 (u : V4) : Fin 5 := ⟨raw4 u, of_decide_eq_true (of_all4 (of_all4 (of_all4 (of_all4 raw4_lt u.1) u.2.1) u.2.2.1) u.2.2.2)⟩
def add4 : C4 → C4 → C4 := p4 (p4 0 1 2 3) (p4 1 2 3 0) (p4 2 3 0 1) (p4 3 0 1 2)
theorem w4_ok : all4 (fun a => all4 fun b => all4 fun c => all4 fun d => let u := raw4 (a,b,c,d)
    all4 fun s => (a == s || u != raw4 (s,b,c,d)) && (b == s || u != raw4 (a,s,c,d)) &&
      (c == s || u != raw4 (a,b,s,d)) && (d == s || u != raw4 (a,b,c,s)) && (s == 0 || u != raw4 (add4 s a, add4 s b, add4 s c, add4 s d))) = true := by decide
theorem eq_add4 : ∀ s x : C4, s + x = add4 s x := by decide
theorem zadd4 : ∀ x : C4, 0 + x = x := by decide

theorem c4_m4_is_5_colorable : IsColorable diagAdj4 5 := ⟨w4, fun ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ ⟨hne, h⟩ => by
  have neB {x y : C4} (hxy : x ≠ y) : (x == y) = false := Bool.eq_false_iff.mpr fun e => hxy (eq_of_beq e)
  have step (s : C4) := of_all4 (of_all4 (of_all4 (of_all4 (of_all4 w4_ok a) b) c) d) s
  intro heq; have hraw : raw4 (a,b,c,d) = raw4 (a',b',c',d') := congrArg Fin.val heq
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨s, hs⟩
  · have hc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (step a')).1).1).1).1; rw [neB fun e => hne (by subst e; rfl), Bool.false_or] at hc; exact bne_iff_ne.mp hc hraw
  · have hc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (step b')).1).1).1).2; rw [neB fun e => hne (by subst e; rfl), Bool.false_or] at hc; exact bne_iff_ne.mp hc hraw
  · have hc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (step c')).1).1).2; rw [neB fun e => hne (by subst e; rfl), Bool.false_or] at hc; exact bne_iff_ne.mp hc hraw
  · have hc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (step d')).1).2; rw [neB fun e => hne (by subst e; rfl), Bool.false_or] at hc; exact bne_iff_ne.mp hc hraw
  · injection hs with e1 e2; injection e2 with e2 e3; injection e3 with e3 e4; subst e1 e2 e3 e4; have hc := (Bool.and_eq_true_iff.mp (step s)).2
    rw [neB fun h0 => hne (by rw [h0, zadd4, zadd4, zadd4, zadd4]), Bool.false_or, ← eq_add4, ← eq_add4, ← eq_add4, ← eq_add4] at hc; exact bne_iff_ne.mp hc hraw⟩
/-- (d) Combined resolution (`χ(Γ_D(C₄, 4)) ≤ 5 < 6 ≤ χ(Γ_D(C₄, 2))`). -/
theorem bound_not_always_attained : ¬ HasCompleteMapping ∧ ¬ IsColorable diagAdj2 5 ∧ IsColorable diagAdj4 5 :=
  ⟨c4_no_complete_mapping, c4_m2_not_5_colorable, c4_m4_is_5_colorable⟩
#print axioms bound_not_always_attained

end
