import Mathlib.Tactic.Eval
import Uniform2754ChainRadiusProofJointRapid22
namespace RadiusMini.Mixed
set_option maxRecDepth 44000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 1500000

def mixed12x0x2 := eval% (RadiusMini.Mixed.rapidQuotes 12 0 2)
theorem mixed12x0x2_ok : ∀ y : Fin 1, ∀ γ : Fin 7,
    fusedValid 12 0 2 y.val γ.val mixed12x0x2[y.val*7+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x0x3 := eval% (RadiusMini.Mixed.rapidQuotes 12 0 3)
theorem mixed12x0x3_ok : ∀ y : Fin 1, ∀ γ : Fin 6,
    fusedValid 12 0 3 y.val γ.val mixed12x0x3[y.val*6+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x0x4 := eval% (RadiusMini.Mixed.rapidQuotes 12 0 4)
theorem mixed12x0x4_ok : ∀ y : Fin 1, ∀ γ : Fin 5,
    fusedValid 12 0 4 y.val γ.val mixed12x0x4[y.val*5+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x0x5 := eval% (RadiusMini.Mixed.rapidQuotes 12 0 5)
theorem mixed12x0x5_ok : ∀ y : Fin 1, ∀ γ : Fin 4,
    fusedValid 12 0 5 y.val γ.val mixed12x0x5[y.val*4+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x0x6 := eval% (RadiusMini.Mixed.rapidQuotes 12 0 6)
theorem mixed12x0x6_ok : ∀ y : Fin 1, ∀ γ : Fin 3,
    fusedValid 12 0 6 y.val γ.val mixed12x0x6[y.val*3+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x0x7 := eval% (RadiusMini.Mixed.rapidQuotes 12 0 7)
theorem mixed12x0x7_ok : ∀ y : Fin 1, ∀ γ : Fin 2,
    fusedValid 12 0 7 y.val γ.val mixed12x0x7[y.val*2+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x0x8 := eval% (RadiusMini.Mixed.rapidQuotes 12 0 8)
theorem mixed12x0x8_ok : ∀ y : Fin 1, ∀ γ : Fin 1,
    fusedValid 12 0 8 y.val γ.val mixed12x0x8[y.val*1+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x1x2 := eval% (RadiusMini.Mixed.rapidQuotes 12 1 2)
theorem mixed12x1x2_ok : ∀ y : Fin 2, ∀ γ : Fin 6,
    fusedValid 12 1 2 y.val γ.val mixed12x1x2[y.val*6+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x1x3 := eval% (RadiusMini.Mixed.rapidQuotes 12 1 3)
theorem mixed12x1x3_ok : ∀ y : Fin 2, ∀ γ : Fin 5,
    fusedValid 12 1 3 y.val γ.val mixed12x1x3[y.val*5+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x1x4 := eval% (RadiusMini.Mixed.rapidQuotes 12 1 4)
theorem mixed12x1x4_ok : ∀ y : Fin 2, ∀ γ : Fin 4,
    fusedValid 12 1 4 y.val γ.val mixed12x1x4[y.val*4+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x1x5 := eval% (RadiusMini.Mixed.rapidQuotes 12 1 5)
theorem mixed12x1x5_ok : ∀ y : Fin 2, ∀ γ : Fin 3,
    fusedValid 12 1 5 y.val γ.val mixed12x1x5[y.val*3+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x1x6 := eval% (RadiusMini.Mixed.rapidQuotes 12 1 6)
theorem mixed12x1x6_ok : ∀ y : Fin 2, ∀ γ : Fin 2,
    fusedValid 12 1 6 y.val γ.val mixed12x1x6[y.val*2+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x1x7 := eval% (RadiusMini.Mixed.rapidQuotes 12 1 7)
theorem mixed12x1x7_ok : ∀ y : Fin 2, ∀ γ : Fin 1,
    fusedValid 12 1 7 y.val γ.val mixed12x1x7[y.val*1+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x2x2 := eval% (RadiusMini.Mixed.rapidQuotes 12 2 2)
theorem mixed12x2x2_ok : ∀ y : Fin 3, ∀ γ : Fin 5,
    fusedValid 12 2 2 y.val γ.val mixed12x2x2[y.val*5+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x2x3 := eval% (RadiusMini.Mixed.rapidQuotes 12 2 3)
theorem mixed12x2x3_ok : ∀ y : Fin 3, ∀ γ : Fin 4,
    fusedValid 12 2 3 y.val γ.val mixed12x2x3[y.val*4+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x2x4 := eval% (RadiusMini.Mixed.rapidQuotes 12 2 4)
theorem mixed12x2x4_ok : ∀ y : Fin 3, ∀ γ : Fin 3,
    fusedValid 12 2 4 y.val γ.val mixed12x2x4[y.val*3+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x2x5 := eval% (RadiusMini.Mixed.rapidQuotes 12 2 5)
theorem mixed12x2x5_ok : ∀ y : Fin 3, ∀ γ : Fin 2,
    fusedValid 12 2 5 y.val γ.val mixed12x2x5[y.val*2+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x2x6 := eval% (RadiusMini.Mixed.rapidQuotes 12 2 6)
theorem mixed12x2x6_ok : ∀ y : Fin 3, ∀ γ : Fin 1,
    fusedValid 12 2 6 y.val γ.val mixed12x2x6[y.val*1+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x3x2 := eval% (RadiusMini.Mixed.rapidQuotes 12 3 2)
theorem mixed12x3x2_ok : ∀ y : Fin 4, ∀ γ : Fin 4,
    fusedValid 12 3 2 y.val γ.val mixed12x3x2[y.val*4+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x3x3 := eval% (RadiusMini.Mixed.rapidQuotes 12 3 3)
theorem mixed12x3x3_ok : ∀ y : Fin 4, ∀ γ : Fin 3,
    fusedValid 12 3 3 y.val γ.val mixed12x3x3[y.val*3+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x3x4 := eval% (RadiusMini.Mixed.rapidQuotes 12 3 4)
theorem mixed12x3x4_ok : ∀ y : Fin 4, ∀ γ : Fin 2,
    fusedValid 12 3 4 y.val γ.val mixed12x3x4[y.val*2+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x3x5 := eval% (RadiusMini.Mixed.rapidQuotes 12 3 5)
theorem mixed12x3x5_ok : ∀ y : Fin 4, ∀ γ : Fin 1,
    fusedValid 12 3 5 y.val γ.val mixed12x3x5[y.val*1+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x4x2 := eval% (RadiusMini.Mixed.rapidQuotes 12 4 2)
theorem mixed12x4x2_ok : ∀ y : Fin 5, ∀ γ : Fin 3,
    fusedValid 12 4 2 y.val γ.val mixed12x4x2[y.val*3+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x4x3 := eval% (RadiusMini.Mixed.rapidQuotes 12 4 3)
theorem mixed12x4x3_ok : ∀ y : Fin 5, ∀ γ : Fin 2,
    fusedValid 12 4 3 y.val γ.val mixed12x4x3[y.val*2+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x4x4 := eval% (RadiusMini.Mixed.rapidQuotes 12 4 4)
theorem mixed12x4x4_ok : ∀ y : Fin 5, ∀ γ : Fin 1,
    fusedValid 12 4 4 y.val γ.val mixed12x4x4[y.val*1+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x5x2 := eval% (RadiusMini.Mixed.rapidQuotes 12 5 2)
theorem mixed12x5x2_ok : ∀ y : Fin 6, ∀ γ : Fin 2,
    fusedValid 12 5 2 y.val γ.val mixed12x5x2[y.val*2+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x5x3 := eval% (RadiusMini.Mixed.rapidQuotes 12 5 3)
theorem mixed12x5x3_ok : ∀ y : Fin 6, ∀ γ : Fin 1,
    fusedValid 12 5 3 y.val γ.val mixed12x5x3[y.val*1+γ.val]! := by
  unfold fusedValid
  decide +kernel
def mixed12x6x2 := eval% (RadiusMini.Mixed.rapidQuotes 12 6 2)
theorem mixed12x6x2_ok : ∀ y : Fin 7, ∀ γ : Fin 1,
    fusedValid 12 6 2 y.val γ.val mixed12x6x2[y.val*1+γ.val]! := by
  unfold fusedValid
  decide +kernel
def panel12 : Nat → Nat → List Nat
  | 0, 2 => mixed12x0x2
  | 0, 3 => mixed12x0x3
  | 0, 4 => mixed12x0x4
  | 0, 5 => mixed12x0x5
  | 0, 6 => mixed12x0x6
  | 0, 7 => mixed12x0x7
  | 0, 8 => mixed12x0x8
  | 1, 2 => mixed12x1x2
  | 1, 3 => mixed12x1x3
  | 1, 4 => mixed12x1x4
  | 1, 5 => mixed12x1x5
  | 1, 6 => mixed12x1x6
  | 1, 7 => mixed12x1x7
  | 2, 2 => mixed12x2x2
  | 2, 3 => mixed12x2x3
  | 2, 4 => mixed12x2x4
  | 2, 5 => mixed12x2x5
  | 2, 6 => mixed12x2x6
  | 3, 2 => mixed12x3x2
  | 3, 3 => mixed12x3x3
  | 3, 4 => mixed12x3x4
  | 3, 5 => mixed12x3x5
  | 4, 2 => mixed12x4x2
  | 4, 3 => mixed12x4x3
  | 4, 4 => mixed12x4x4
  | 5, 2 => mixed12x5x2
  | 5, 3 => mixed12x5x3
  | 6, 2 => mixed12x6x2
  | _, _ => []
theorem panel12_ok : ∀ p : Nat, p ≤ 6 → ∀ D : Nat, 2 ≤ D → D ≤ 8-p →
    ∀ y : Nat, y ≤ p → ∀ γ : Nat, γ ≤ 8-p-D →
    fusedValid 12 p D y γ (panel12 p D)[y*(9-p-D)+γ]!
  | 0, _, 2, _, _, y, hy, γ, hγ => mixed12x0x2_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 0, _, 3, _, _, y, hy, γ, hγ => mixed12x0x3_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 0, _, 4, _, _, y, hy, γ, hγ => mixed12x0x4_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 0, _, 5, _, _, y, hy, γ, hγ => mixed12x0x5_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 0, _, 6, _, _, y, hy, γ, hγ => mixed12x0x6_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 0, _, 7, _, _, y, hy, γ, hγ => mixed12x0x7_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 0, _, 8, _, _, y, hy, γ, hγ => mixed12x0x8_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 1, _, 2, _, _, y, hy, γ, hγ => mixed12x1x2_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 1, _, 3, _, _, y, hy, γ, hγ => mixed12x1x3_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 1, _, 4, _, _, y, hy, γ, hγ => mixed12x1x4_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 1, _, 5, _, _, y, hy, γ, hγ => mixed12x1x5_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 1, _, 6, _, _, y, hy, γ, hγ => mixed12x1x6_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 1, _, 7, _, _, y, hy, γ, hγ => mixed12x1x7_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 2, _, 2, _, _, y, hy, γ, hγ => mixed12x2x2_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 2, _, 3, _, _, y, hy, γ, hγ => mixed12x2x3_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 2, _, 4, _, _, y, hy, γ, hγ => mixed12x2x4_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 2, _, 5, _, _, y, hy, γ, hγ => mixed12x2x5_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 2, _, 6, _, _, y, hy, γ, hγ => mixed12x2x6_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 3, _, 2, _, _, y, hy, γ, hγ => mixed12x3x2_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 3, _, 3, _, _, y, hy, γ, hγ => mixed12x3x3_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 3, _, 4, _, _, y, hy, γ, hγ => mixed12x3x4_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 3, _, 5, _, _, y, hy, γ, hγ => mixed12x3x5_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 4, _, 2, _, _, y, hy, γ, hγ => mixed12x4x2_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 4, _, 3, _, _, y, hy, γ, hγ => mixed12x4x3_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 4, _, 4, _, _, y, hy, γ, hγ => mixed12x4x4_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 5, _, 2, _, _, y, hy, γ, hγ => mixed12x5x2_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 5, _, 3, _, _, y, hy, γ, hγ => mixed12x5x3_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 6, _, 2, _, _, y, hy, γ, hγ => mixed12x6x2_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 0, _, 0, _, _, _, _, _, _ => by omega
  | 0, _, 1, _, _, _, _, _, _ => by omega
  | 0, _, D+9, _, _, _, _, _, _ => by omega
  | 1, _, 0, _, _, _, _, _, _ => by omega
  | 1, _, 1, _, _, _, _, _, _ => by omega
  | 1, _, D+8, _, _, _, _, _, _ => by omega
  | 2, _, 0, _, _, _, _, _, _ => by omega
  | 2, _, 1, _, _, _, _, _, _ => by omega
  | 2, _, D+7, _, _, _, _, _, _ => by omega
  | 3, _, 0, _, _, _, _, _, _ => by omega
  | 3, _, 1, _, _, _, _, _, _ => by omega
  | 3, _, D+6, _, _, _, _, _, _ => by omega
  | 4, _, 0, _, _, _, _, _, _ => by omega
  | 4, _, 1, _, _, _, _, _, _ => by omega
  | 4, _, D+5, _, _, _, _, _, _ => by omega
  | 5, _, 0, _, _, _, _, _, _ => by omega
  | 5, _, 1, _, _, _, _, _, _ => by omega
  | 5, _, D+4, _, _, _, _, _, _ => by omega
  | 6, _, 0, _, _, _, _, _, _ => by omega
  | 6, _, 1, _, _, _, _, _, _ => by omega
  | 6, _, D+3, _, _, _, _, _, _ => by omega
  | p+7, _, _, _, _, _, _, _, _ => by omega
#print axioms panel12_ok
end RadiusMini.Mixed
