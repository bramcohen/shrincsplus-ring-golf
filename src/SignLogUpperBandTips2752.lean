import SignLogUpperBandJoin2752

/-! See SignLogUpperBands2752.md. -/
noncomputable section
namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

open Uniform2752.Digest (Place)
open UpperModel (Kit Atom Built AtPos combine full single double shortDec short_low firstAt twiceAt)
open OwnerModel (lhs rhs labelDec label_low)
open LowerFrames (leafIndex)
variable {p : Place} {Q : Type} {z : Q → Ans} {site : Fin 1024}
open Uniform2752.JoinTails (widths moduli)
open UpperModel (all_join charged_join charged square fixedStep upgrade nextShape level agreeAt)
variable {c d m : ℕ} {k : Fin 3} {ds : List (ℕ × ℕ)} {dec : Ans → Label}
variable {lo hi b f g u₁ v₁ u₂ v₂ : ℕ}
open UpperModel (plain deep shallow block htZero htOne htTwo numberZero numberOne numberTwo)

def plainBand : Band .ht0 9 0 0 512 single where
  name j _ high := plain j (Nat.zero_le _) (by simpa [UpperModel.block] using high)
  ok j _ high := by
    apply models_single (site := ⟨j,by omega⟩)
    · change 512 ≤ 512+j
      omega
    · change capacity .ht0 (512+j) = 8
      simp only [capacity,LogHeap.schedule]
      split_ifs <;> first | rfl | omega
    · change j = leafIndex .ht0 (512+j)
      simp only [leafIndex,count,cut,choose]
      split <;> omega
    · rfl

def doubleBand : Band .ht2 9 0 0 512 (double 8) where
  name j _ high := deep (Nat.le_refl 8) j (Nat.zero_le _) (by simp [UpperModel.block]; omega)
  ok j _ high := by
    apply models_double (site := ⟨j,by omega⟩) (Nat.le_refl 8) (by decide)
    · change 512 ≤ 512+j
      omega
    · change capacity .ht2 (512+j) = 8
      simp only [capacity,LogHeap.schedule]
      split_ifs <;> first | rfl | omega
    · change j = leafIndex .ht2 (512+j)
      simp only [leafIndex,count,cut,choose]
      split <;> omega
    · decide

def deepBand : Band .ht1 10 0 0 960 (double 3) where
  name j _ high := deep (by decide : 3 ≤ 8) j (Nat.zero_le _) (by simpa [UpperModel.block] using high)
  ok j _ high := by
    apply models_double (site := ⟨j,by omega⟩) (by decide : 3 ≤ 8) (by decide)
    · change 992 ≤ 1024+j
      omega
    · change capacity .ht1 (1024+j) = 3
      simp only [capacity,LogHeap.schedule]
      split_ifs <;> first | rfl | omega
    · change j = leafIndex .ht1 (1024+j)
      simp only [leafIndex,count,cut,choose]
      split <;> omega
    · decide

def shallowBand : Band .ht1 9 1 480 512 (double 3) where
  name j low high := shallow j (by unfold UpperModel.block; omega) (by unfold UpperModel.block; omega)
  ok j low high := by
    apply models_double (site := ⟨j+480,by omega⟩) (by decide : 3 ≤ 8) (by decide)
    · change 992 ≤ 512+j
      omega
    · change capacity .ht1 (512+j) = 3
      simp only [capacity,LogHeap.schedule]
      split_ifs <;> first | rfl | omega
    · change j+480 = leafIndex .ht1 (512+j)
      simp only [leafIndex,count,cut,choose]
      split <;> omega
    · decide

#print axioms plainBand
#print axioms doubleBand
#print axioms deepBand
#print axioms shallowBand

end Alias29.U2752.LogHeap.Logical.Upper
end
