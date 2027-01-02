import Uniform2752NonceMixedArm
import SignLogA5HalfChain2752

/-! Half launches read the linked quarters in order. See NonceMixedRoot2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf RiscvZkvm.Rv64
open _root_.Alias29.U2752.Signer.Scan.Stores.Owner (Height)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (LocalSeek Paid OrdinaryRows)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
  (Fill halfFill Slot Paired History addrOf quarterSlot halfSlot linkedReads copyLoad quarterAddr)
open _root_.Alias29.U2752.Signer.MenuChain (spec load)
open _root_.Alias29.U2752.Signer.MenuMiss (parent quarter)
open MenuRisk (Width)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

variable {h : Height} {L : Finset (Slot h)} {o : Fin h.count} {j : Fin 2}
    {k : Fin 25} {l r : Fin 5} {a b s v w z : MachineState} {H : BitVec 64}

private theorem halfCall (q : Hash) (H : BitVec 64) (d : ℕ)
    (ln : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.HalfPath.Linked o j k l r s) (mem : w.mem = s.mem)
    (left : w.getReg .x6 = quarter o.val j.val 0 l.val)
    (right : w.getReg .x7 = quarter o.val j.val 1 r.val) :
    (spec q w H (parent o.val j.val) d 0).1 =
      (halfFill s H o.val j (addrOf (halfSlot o j k))).node q 0 := by
  obtain ⟨one,two⟩ := linkedReads (s := s) ln rfl
  simp only [spec,left,right,copyLoad mem,halfFill,Fill.node,Fill.start,one,two,quarterAddr]
  exact (Fill.walk_zero q _ _ d 7 _).symm

theorem mixedHalfCall {x : Paid} {y d e : ℕ} {g : Hash}
    (rows : OrdinaryRows x a) (start : LocalSeek x.p y b) (tag : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header x.p H)
    (same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (Ordered.canonical x.p) g)
    (hist : History x.h x.p a L s) (cache : Paired L s v)
    (ho : o.val < (width x.p).owners)
    (i : Rank x.p ⟨j.val,by omega⟩)
    (key : k.val = i.val) (nl : l.val = Width.coord i.val false) (nr : r.val = Width.coord i.val true)
    (hl : quarterSlot o j 0 l ∈ L) (hr : quarterSlot o j 1 r ∈ L)
    (ls : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.HalfPath.Linked o j k l r s) (lv : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.HalfPath.Linked o j k l r v)
    (mw : w.mem = s.mem) (mz : z.mem = v.mem)
    (lw : w.getReg .x6 = quarter o.val j.val 0 l.val)
    (rw' : w.getReg .x7 = quarter o.val j.val 1 r.val)
    (lz : z.getReg .x6 = quarter o.val j.val 0 l.val)
    (rz : z.getReg .x7 = quarter o.val j.val 1 r.val) :
    (spec g z H (parent o.val j.val) e 0).1 = (spec x.h w H (parent o.val j.val) d 0).1 ∧
    InsertCalls (p := x.p) g (halfSlot o j k) (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.requests g z H (parent o.val j.val) 0) := by
  rw [halfCall g H e lv mz lz rz,halfCall x.h H d ls mw lw rw']
  let own : Owner x.p := ⟨o.val,ho⟩
  let t : Fin 6 := ⟨j.val,by omega⟩
  have ht : t.val < 2 := j.isLt
  obtain ⟨sl,sr⟩ := linkedReads (s := s) ls rfl
  obtain ⟨vl,vr⟩ := linkedReads (s := v) lv rfl
  have pair := mixedHalf (s := s) (v := v) (ptr := addrOf (halfSlot o j k))
    rows start tag same own ht i
  have facts := pair (by
    rw [childFill_eq a H own ht i false l nl]
    simp only [halfFill,sl]
    exact (hist.quarterStored tag hl).1) (by
    rw [childFill_eq a H own ht i true r nr]
    simp only [halfFill,sr]
    exact (hist.quarterStored tag hr).1) (by
    simp only [halfFill,vl,sl]
    exact (cache.live _ hl).root) (by
    simp only [halfFill,vr,sr]
    exact (cache.live _ hr).root)
  refine ⟨facts.1.symm,insertCalls (s := z) (z := halfSlot o j k) facts.2 ?_ ?_ ?_⟩
  · refine ⟨o,rfl,?_⟩
    rw [dif_pos ht]
    exact ⟨k,key,rfl⟩
  · simp only [lz,copyLoad mz,halfFill,vl,quarterAddr]
  · simp only [rz,copyLoad mz,halfFill,vr,quarterAddr]

#print axioms halfCall
#print axioms mixedHalfCall
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
