import R3uSource2752

/-! See R3uReturn2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752
open Alias29.U2752.Signer.Scan.Attached (Layer resultPC)
open Alias29.U2752.Signer.Scan.Attached.Route (Request)
open Alias29.U2752.SignerLog.Scan (lowerRow)
open Alias29.U2752.SignerLog.Scan.TargetStages (rowIndex missPC)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix)
open Alias29.U2752.LogHeap.Logical (Source source)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber PaidMiss)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (addr upperDigits)
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (index)
open Uniform2752.CountScreen (newCT)
variable {l : Layer} {p y : Place} {h : Hash}
  {old decoded o s v w u : MachineState} {n k m : ℕ}

theorem extend_zero
    (path : Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) w u m)
    (back : u.pc = resultPC l) (zero : u.getReg .x10 = 0) :
    ∃ z, Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) w z (m+4) ∧
      z.pc = missPC l := by
  have atCaller : u.pc = (lowerRow l).caller := back.trans (by cases l <;> rfl)
  obtain ⟨z,tail,pc,_,_⟩ :=
    SignerLog.Refusal.Row.stopped_zero h (lowerRow l) u atCaller zero
  have cut : (lowerRow l).test = SignerLog.Scan.TargetStages.stop l := by cases l <;> rfl
  rw [cut] at tail
  exact ⟨z,path.trans tail,pc.trans (by cases l <;> rfl)⟩

variable {D : Finset Query}

def returnedZero (p : Place) (l : Layer) (t : Tri (layerNumber l).val)
    (c : Fin (newCT (layerNumber l).succ.val))
    (block : Cell D (addr (index (layerNumber l)).val p) → Ans) : Prop :=
  ∃ (h : Hash) (y : Place) (old decoded o s v w u : MachineState) (n k m : ℕ),
    fullBlock block h ∧ addr (rowIndex l).val y = addr (rowIndex l).val p ∧
    Request LogCap.extra old decoded y n k l o ∧ Signer.Scan.allCounts (Signer.Scan.Bitmap.mem o) ∧
    (o.getMem 0x18f0).toNat = c.val ∧
    LowerFrames.Leaf l (resultPC l) o s ∧ SignerLog.Leaf.Built l h s v ∧
    storesTri l v t ∧ LogHeap.First l v w ∧
    Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) w u m ∧
    u.pc = resultPC l ∧ u.getReg .x10 = 0

theorem recorded_of_return {t : Tri (layerNumber l).val}
    {c : Fin (newCT (layerNumber l).succ.val)}
    {block : Cell D (addr (index (layerNumber l)).val p) → Ans}
    (ret : returnedZero p l t c block) : recordedZero p l t c block := by
  obtain ⟨h,y,old,decoded,o,s,v,w,u,n,k,m,all,same,req,tab,carry,lead,built,
    tagged,first,path,pc,zero⟩ := ret
  obtain ⟨z,steps,miss⟩ := extend_zero path pc zero
  exact ⟨h,all,y,old,decoded,o,s,v,w,z,n,k,m+4,same,req,tab,carry,lead,built,
    tagged_source same req lead built tagged,first,steps,miss⟩

structure ReturnedZeros (C : Calls D) : Prop where
  top : ∀ d t c v, (C.ht2 d).zero t c v →
    returnedZero (D := D) (0,0,0,d) .ht2 t c v
  suffix : ∀ s t c v, (C.ht1 s).zero t c v →
    returnedZero (D := D) (0,0,s) .ht1 t c v
  branch : ∀ b t c v, (C.ht0 b).zero t c v →
    returnedZero (D := D) (0,b) .ht0 t c v

theorem ReturnedZeros.records {C : Calls D} (runs : ReturnedZeros C) : RecordedZeros C where
  top d t c v zero := recorded_of_return (runs.top d t c v zero)
  suffix s t c v zero := recorded_of_return (runs.suffix s t c v zero)
  branch b t c v zero := recorded_of_return (runs.branch b t c v zero)

#print axioms extend_zero
#print axioms recorded_of_return
#print axioms ReturnedZeros.records
end Uniform2752.Reuse.Mask.LogRows
end
