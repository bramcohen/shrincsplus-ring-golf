import Uniform2754ChainRadiusProofJointMixedBatch22
namespace RadiusMini.Mixed
set_option maxRecDepth 44000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 1500000

def mixed3x0x2 := eval% quoteList 3 0 2
theorem mixed3x0x2_ok : panelCheck 3 0 2 mixed3x0x2 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x0x3 := eval% quoteList 3 0 3
theorem mixed3x0x3_ok : panelCheck 3 0 3 mixed3x0x3 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x0x4 := eval% quoteList 3 0 4
theorem mixed3x0x4_ok : panelCheck 3 0 4 mixed3x0x4 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x0x5 := eval% quoteList 3 0 5
theorem mixed3x0x5_ok : panelCheck 3 0 5 mixed3x0x5 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x0x6 := eval% quoteList 3 0 6
theorem mixed3x0x6_ok : panelCheck 3 0 6 mixed3x0x6 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x0x7 := eval% quoteList 3 0 7
theorem mixed3x0x7_ok : panelCheck 3 0 7 mixed3x0x7 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x0x8 := eval% quoteList 3 0 8
theorem mixed3x0x8_ok : panelCheck 3 0 8 mixed3x0x8 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x1x2 := eval% quoteList 3 1 2
theorem mixed3x1x2_ok : panelCheck 3 1 2 mixed3x1x2 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x1x3 := eval% quoteList 3 1 3
theorem mixed3x1x3_ok : panelCheck 3 1 3 mixed3x1x3 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x1x4 := eval% quoteList 3 1 4
theorem mixed3x1x4_ok : panelCheck 3 1 4 mixed3x1x4 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x1x5 := eval% quoteList 3 1 5
theorem mixed3x1x5_ok : panelCheck 3 1 5 mixed3x1x5 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x1x6 := eval% quoteList 3 1 6
theorem mixed3x1x6_ok : panelCheck 3 1 6 mixed3x1x6 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x1x7 := eval% quoteList 3 1 7
theorem mixed3x1x7_ok : panelCheck 3 1 7 mixed3x1x7 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x2x2 := eval% quoteList 3 2 2
theorem mixed3x2x2_ok : panelCheck 3 2 2 mixed3x2x2 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x2x3 := eval% quoteList 3 2 3
theorem mixed3x2x3_ok : panelCheck 3 2 3 mixed3x2x3 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x2x4 := eval% quoteList 3 2 4
theorem mixed3x2x4_ok : panelCheck 3 2 4 mixed3x2x4 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x2x5 := eval% quoteList 3 2 5
theorem mixed3x2x5_ok : panelCheck 3 2 5 mixed3x2x5 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x2x6 := eval% quoteList 3 2 6
theorem mixed3x2x6_ok : panelCheck 3 2 6 mixed3x2x6 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x3x2 := eval% quoteList 3 3 2
theorem mixed3x3x2_ok : panelCheck 3 3 2 mixed3x3x2 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x3x3 := eval% quoteList 3 3 3
theorem mixed3x3x3_ok : panelCheck 3 3 3 mixed3x3x3 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x3x4 := eval% quoteList 3 3 4
theorem mixed3x3x4_ok : panelCheck 3 3 4 mixed3x3x4 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x3x5 := eval% quoteList 3 3 5
theorem mixed3x3x5_ok : panelCheck 3 3 5 mixed3x3x5 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x4x2 := eval% quoteList 3 4 2
theorem mixed3x4x2_ok : panelCheck 3 4 2 mixed3x4x2 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x4x3 := eval% quoteList 3 4 3
theorem mixed3x4x3_ok : panelCheck 3 4 3 mixed3x4x3 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x4x4 := eval% quoteList 3 4 4
theorem mixed3x4x4_ok : panelCheck 3 4 4 mixed3x4x4 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x5x2 := eval% quoteList 3 5 2
theorem mixed3x5x2_ok : panelCheck 3 5 2 mixed3x5x2 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x5x3 := eval% quoteList 3 5 3
theorem mixed3x5x3_ok : panelCheck 3 5 3 mixed3x5x3 := by
  unfold panelCheck fusedValid
  decide +kernel
def mixed3x6x2 := eval% quoteList 3 6 2
theorem mixed3x6x2_ok : panelCheck 3 6 2 mixed3x6x2 := by
  unfold panelCheck fusedValid
  decide +kernel
def panel3 : Nat → Nat → List Nat
  | 0, 2 => mixed3x0x2
  | 0, 3 => mixed3x0x3
  | 0, 4 => mixed3x0x4
  | 0, 5 => mixed3x0x5
  | 0, 6 => mixed3x0x6
  | 0, 7 => mixed3x0x7
  | 0, 8 => mixed3x0x8
  | 1, 2 => mixed3x1x2
  | 1, 3 => mixed3x1x3
  | 1, 4 => mixed3x1x4
  | 1, 5 => mixed3x1x5
  | 1, 6 => mixed3x1x6
  | 1, 7 => mixed3x1x7
  | 2, 2 => mixed3x2x2
  | 2, 3 => mixed3x2x3
  | 2, 4 => mixed3x2x4
  | 2, 5 => mixed3x2x5
  | 2, 6 => mixed3x2x6
  | 3, 2 => mixed3x3x2
  | 3, 3 => mixed3x3x3
  | 3, 4 => mixed3x3x4
  | 3, 5 => mixed3x3x5
  | 4, 2 => mixed3x4x2
  | 4, 3 => mixed3x4x3
  | 4, 4 => mixed3x4x4
  | 5, 2 => mixed3x5x2
  | 5, 3 => mixed3x5x3
  | 6, 2 => mixed3x6x2
  | _, _ => []
theorem panel3_ok : ∀ p : Nat, p ≤ 6 → ∀ D : Nat, 2 ≤ D → D ≤ 8-p →
    ∀ y : Nat, y ≤ p → ∀ γ : Nat, γ ≤ 8-p-D →
    fusedValid 3 p D y γ (panel3 p D)[y*(9-p-D)+γ]!
  | 0, _, 2, _, _, y, hy, γ, hγ => mixed3x0x2_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 0, _, 3, _, _, y, hy, γ, hγ => mixed3x0x3_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 0, _, 4, _, _, y, hy, γ, hγ => mixed3x0x4_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 0, _, 5, _, _, y, hy, γ, hγ => mixed3x0x5_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 0, _, 6, _, _, y, hy, γ, hγ => mixed3x0x6_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 0, _, 7, _, _, y, hy, γ, hγ => mixed3x0x7_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 0, _, 8, _, _, y, hy, γ, hγ => mixed3x0x8_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 1, _, 2, _, _, y, hy, γ, hγ => mixed3x1x2_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 1, _, 3, _, _, y, hy, γ, hγ => mixed3x1x3_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 1, _, 4, _, _, y, hy, γ, hγ => mixed3x1x4_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 1, _, 5, _, _, y, hy, γ, hγ => mixed3x1x5_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 1, _, 6, _, _, y, hy, γ, hγ => mixed3x1x6_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 1, _, 7, _, _, y, hy, γ, hγ => mixed3x1x7_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 2, _, 2, _, _, y, hy, γ, hγ => mixed3x2x2_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 2, _, 3, _, _, y, hy, γ, hγ => mixed3x2x3_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 2, _, 4, _, _, y, hy, γ, hγ => mixed3x2x4_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 2, _, 5, _, _, y, hy, γ, hγ => mixed3x2x5_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 2, _, 6, _, _, y, hy, γ, hγ => mixed3x2x6_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 3, _, 2, _, _, y, hy, γ, hγ => mixed3x3x2_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 3, _, 3, _, _, y, hy, γ, hγ => mixed3x3x3_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 3, _, 4, _, _, y, hy, γ, hγ => mixed3x3x4_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 3, _, 5, _, _, y, hy, γ, hγ => mixed3x3x5_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 4, _, 2, _, _, y, hy, γ, hγ => mixed3x4x2_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 4, _, 3, _, _, y, hy, γ, hγ => mixed3x4x3_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 4, _, 4, _, _, y, hy, γ, hγ => mixed3x4x4_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 5, _, 2, _, _, y, hy, γ, hγ => mixed3x5x2_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 5, _, 3, _, _, y, hy, γ, hγ => mixed3x5x3_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
  | 6, _, 2, _, _, y, hy, γ, hγ => mixed3x6x2_ok ⟨y, by omega⟩ ⟨γ, by omega⟩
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
#print axioms panel3_ok
end RadiusMini.Mixed
