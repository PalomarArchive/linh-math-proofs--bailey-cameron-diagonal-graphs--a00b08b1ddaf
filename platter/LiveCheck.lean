module

@[expose] public section

/-!
# 1-Click Zero-Import Check: Diagonal Graph Disproof (Bailey–Cameron–Praeger–Schneider Problem 8.3)
* Group `C₄ = Z₄`: no complete mapping (`c4_no_complete_mapping`), `χ(Γ_D(C₄, 2)) > 5` (`c4_m2_not_5_colorable`),
  yet `χ(Γ_D(C₄, 4)) ≤ 5` via an explicit 256-vertex 5-coloring (`c4_m4_5_colorable`, zero imports).
-/

abbrev C4 := Fin 4
def all4 (p : C4 → Bool) : Bool := (p 0 && p 1) && (p 2 && p 3)
def add4 (a b : C4) : C4 := ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- (1) `C₄` has no complete mapping: for all `4⁴ = 256` maps `φ : C₄ → C₄`, `φ` and `x ↦ x + φ(x)` cannot both be bijective. -/
def bij4 (f0 f1 f2 f3 : C4) : Bool :=
  (f0 != f1 && f0 != f2 && f0 != f3) && (f1 != f2 && f1 != f3 && f2 != f3)

theorem c4_no_complete_mapping :
    (all4 fun f0 => all4 fun f1 => all4 fun f2 => all4 fun f3 =>
      !(bij4 f0 f1 f2 f3 && bij4 f0 (add4 1 f1) (add4 2 f2) (add4 3 f3))) = true := by decide

/-- (2) `Γ_D(C₄, 2)` has independence number `≤ 3` (no 4-element transversal of rows, cols & diagonals), so `χ ≥ ⌈16/3⌉ = 6`. -/
theorem c4_m2_alpha_le_3 :
    (all4 fun c0 => all4 fun c1 => all4 fun c2 => all4 fun c3 =>
      !(bij4 c0 c1 c2 c3 &&
        c1 != add4 1 c0 && c2 != add4 2 c0 && c3 != add4 3 c0 &&
        c2 != add4 1 c1 && c3 != add4 2 c1 && c3 != add4 1 c2)) = true := by decide

/-- (3) Explicit 256-vertex proper 5-coloring of `Γ_D(C₄, 4)` (`16 × 16` hex rows `(a,b)` × `(c,d)`): all `3,840` directed edges checked. -/
def rowHex : C4 → C4 → Nat
  | ⟨0,_⟩, ⟨0,_⟩ => 0x0342312042032031 | ⟨0,_⟩, ⟨1,_⟩ => 0x3214204114324120
  | ⟨0,_⟩, ⟨2,_⟩ => 0x4130130230410213 | ⟨0,_⟩, _     => 0x2401421301241342
  | ⟨1,_⟩, ⟨0,_⟩ => 0x3410430210340243 | ⟨1,_⟩, ⟨1,_⟩ => 0x4021021321401302
  | ⟨1,_⟩, ⟨2,_⟩ => 0x2304314004234031 | ⟨1,_⟩, _     => 0x1243203143123120
  | ⟨2,_⟩, ⟨0,_⟩ => 0x1204203104123120 | ⟨2,_⟩, ⟨1,_⟩ => 0x0143342043012034
  | ⟨2,_⟩, ⟨2,_⟩ => 0x3421021321341302 | ⟨2,_⟩, _     => 0x4032130432400413
  | _,     ⟨0,_⟩ => 0x4123021423411402 | _,     ⟨1,_⟩ => 0x2430130230240213
  | _,     ⟨2,_⟩ => 0x1042243142103124 | _,     _     => 0x0314312014032031

def col4 (a b c d : C4) : Nat := ((rowHex a b) >>> (60 - 4 * (4 * c.val + d.val))) &&& 15

theorem c4_m4_5_colorable :
    (all4 fun a => all4 fun b => all4 fun c => all4 fun d =>
      let u := col4 a b c d
      decide (u < 5) && all4 fun s => s == 0 ||
        ((u != col4 (add4 s a) b c d && u != col4 a (add4 s b) c d) &&
         (u != col4 a b (add4 s c) d && u != col4 a b c (add4 s d)) &&
         (u != col4 (add4 s a) (add4 s b) (add4 s c) (add4 s d)))) = true := by decide

#print axioms c4_no_complete_mapping
#print axioms c4_m2_alpha_le_3
#print axioms c4_m4_5_colorable

end
