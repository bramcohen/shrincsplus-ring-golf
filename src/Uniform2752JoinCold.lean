import Uniform2752JoinFrameKeys
import Uniform2752JoinLowerLoop

/-! At installation, every cursor is empty. The root and internal
nodes satisfy the same prefix invariant before receiving their first draw. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

variable {l : Layer} {s : MachineState} {j : Nat}

variable {t : MachineState}

theorem initial_covered (ready : LowerFrames.Ready l s t) : Covered t l := by
  intro i lo hi
  have h := empty_list (ready.read i lo (by omega)) (by omega)
  rw [drawsAt,stepAt,cursorAt,h.step,h.cur]
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem initial_root (ready : LowerFrames.Ready l s t) (plan : Plan)
    (left : plan.label 2 = modulus l 1) (right : plan.label 3 = modulus l 1) :
    RootData plan l t ∧ Offers plan l t [] := by
  have hi : 3 < count l := by cases l <;> decide
  have h := ready.read 1 le_rfl (by omega)
  have row := empty_list h (by omega)
  refine ⟨⟨?_,left,right⟩,?_⟩
  · rw [left_read h (by omega),if_pos (by omega)]
  · rw [Offers,stepAt,cursorAt,row.step,row.cur]
    exact Uniform2752.JoinState.start

theorem initial_parked (h : EmptyList l j t) (x y : JoinRecover.Child) (m : Nat)
    (v : Uniform2752.JoinPackets.Body → Uniform2752.JoinClean.Value) :
    Parked t (base j) x y m (capacity l j) (start l j) (modulus l (j/2)) v [] := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · rw [h.step,h.cur];exact Uniform2752.JoinState.start
  · intro i hi;exact absurd hi (Nat.not_lt_zero _)
  · intro i hi;exact absurd hi (Nat.not_lt_zero _)
  · rw [h.last];rfl

theorem initial_fixed (ready : LowerFrames.Ready l s t) (lo : 2 ≤ j)
    (inner : j < count l/2) :
    Fixed t l j (LowerFrames.header l j (LowerFrames.origin l j) (LowerFrames.level l j)) := by
  have h := ready.read j (by omega) (by omega)
  have row := empty_list h (by omega)
  exact ⟨row.first,row.limit,(left_read h (by omega)).trans (if_pos inner),parent_read h (by omega),
    label_read (ready.read _ (by omega) (by omega)),header_read h,row.out,row.used,row.stop⟩

#print axioms initial_covered
#print axioms initial_root
#print axioms initial_parked
#print axioms initial_fixed
end
end Alias29.U2752.JoinSweep
