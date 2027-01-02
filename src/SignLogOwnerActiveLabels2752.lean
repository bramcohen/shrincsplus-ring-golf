import SignLogOwnerDeepClear2752
import SignLogRingReadCopy2752
import ReaderOwnerIndexed2752
import VerifierRootWordBounds

/-! See SignLogOwnerActiveLabels2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Verifier.RootWords (Fits amount amount_lt ordinary_fit decode_fit)
open Alias29.U2752.SignerLog.Scan.TargetStages (KeptCopy)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (ordinaryNode)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (Inputs Endpoint Represents LoadAt)
open Stores.Owner (Height)

variable {f : Hash} {s t u x : MachineState} {d k m : Nat} {H : Height}

theorem rowTwoFits (row : RowWay f d 2 s t) (input : RowInput d 2 s)
    (pad : s.getMem 4112 = 0) (bound : degree s 2 < 64) (hi : m < width d 2) :
    Fits (labelAt t 2 m) := by
  obtain ⟨a,e,first,tags,last,line,_⟩ := row.turn
  have zero : a.getMem 4112 = 0 := (congrFun first 4112).trans pad
  have cells := line.cells (width_max _ _) (by decide) bound zero (input.setup tags)
  have guard : a.getReg .x31 = 0 := tags.guard.trans (if_neg (by decide))
  rw [Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.RowRead.label_move last,← (cells.data m hi).parent guard,parentAt]
  exact ordinary_fit _ _ _ _ _ (decode_fit _)

theorem endRowsFit (log : DescentLog f d (k+1) s t) (input : RowInput d (k+2) s)
    (pad : s.getMem 4112 = 0) (bound : degree s 2 < 64) (hi : m < width d 2) :
    Fits (labelAt t 2 m) := by
  induction k generalizing s with
  | zero =>
    cases log with
    | step row rest =>
      cases rest
      exact rowTwoFits row input pad bound hi
  | succ k ih =>
    cases log with
    | step row rest =>
      obtain ⟨_,_,_,_,_,_,done⟩ := row.turn
      exact ih rest ⟨input.ok.move row.frame,input.last.move row.frame,fun _ => (done input).radix⟩
        ((row.frame 4112 (by decide)).trans pad)
        ((row.frame.degree_eq (by decide)).trans_lt bound)

def clearValue (u : MachineState) (m : ℕ) : Endpoint :=
  ⟨amount (ordinaryNode u (Row2.dst .labels m)) % 2^129,Nat.mod_lt _ (by decide)⟩

def clearInputs (u : MachineState) : Inputs :=
  fun j => (clearValue u (2*j.val),clearValue u (2*j.val+1))

theorem copiedRep (log : CopiedLog f H.value.toNat s u) (caps : Caps s)
    (kept : KeptCopy u t) (hi : m < 8*H.count) :
    Represents (Signer.MenuChain.load t (Row2.dst .labels m)) (clearValue u m) := by
  obtain ⟨a,y,meta,input,path,last,out⟩ := log
  have same : KeptCopy u u := ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  have widthEq : width H.value.toNat 2 = 8*H.count := by cases H <;> decide
  have fit := endRowsFit (k := 43) path input meta.pad (LogCharge.degreeTwo meta caps)
    (m := m) (by rw [widthEq]; exact hi)
  change amount (ordinaryNode t (Row2.dst .labels m)) =
    amount (ordinaryNode u (Row2.dst .labels m)) % 2^129
  rw [Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.RowRead.copiedLabel out last kept m hi,Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.RowRead.copiedLabel out last same m hi,
    Nat.mod_eq_of_lt (amount_lt fit)]

theorem activeLabels (log : CopiedLog f H.value.toNat s u) (caps : Caps s)
    (kept : KeptCopy u t) (o : Fin 64) (live : o.val < H.count) :
    LoadAt t (clearInputs u) o := by
  intro b e hb he j hj
  have first : Signer.MenuMiss.row o.val b e = Row2.dst .labels (2*j.val) := by
    rw [Signer.MenuMiss.row,Row2.dst,show 0x44000 + 64*(4*o.val+2*b+e) =
      0x44000 + 32*(2*j.val) by omega]
    rfl
  have second : Signer.MenuMiss.row o.val b e + 32 = Row2.dst .labels (2*j.val+1) := by
    rw [first,Row2.dst,Row2.dst,show 0x44000 + 32*(2*j.val+1) =
      0x44000 + 32*(2*j.val) + 32 by omega,Row2.word,Row2.word]
    exact (BitVec.ofNat_add ..).symm
  rw [second,first]
  exact ⟨copiedRep (H := H) log caps kept (m := 2*j.val) (by omega),
    copiedRep (H := H) log caps kept (m := 2*j.val+1) (by omega)⟩

#print axioms rowTwoFits
#print axioms endRowsFit
#print axioms copiedRep
#print axioms activeLabels
end Alias29.U2752.Signer.Scan.RingRows.Twin
end
