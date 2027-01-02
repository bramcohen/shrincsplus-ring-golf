import Uniform2752NonceOwnerHalf
import Uniform2752NonceBeforeOperands

/-! See ReaderOwnerRank2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open MenuRisk (Width)
open _root_.Alias29.U2752.Signer.Scan.Stores.Owner (Height)
open _root_.Alias29.U2752.Signer.Scan.Reveal.Opening (Row)
open _root_.Alias29.U2752.Signer.MenuChain (load)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Chain)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
  (Fill History Slot quarterSlot halfSlot addrOf quarterFill halfFill)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

open _root_.Alias29.U2752.Signer.MenuMiss (degree)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid)

namespace Snapshot.AtOffer
variable {p : P} {r : Snapshot p} {x : Paid} {v i : MachineState}
  {o : Owner p} {t : Fin 6} {m : Rank p t} {ptr : BitVec 64}

theorem linkedRank (a : r.AtOffer x v i) {h : t.val < 2} (link : r.linked o h m ptr) :
    AtRank x.h (physicalZeros x.sk x.h p) o t m
      (halfFill r.after r.header o.val ⟨t.val,h⟩ ptr) := by
  have ops := r.realOperands a.real
  have tag := a.real.1
  have hist := a.real.2.1
  let zeros := physicalZeros x.sk x.h p
  have atQ (u : Fin 6) (hu : 2 ≤ u.val) (j : Rank p u) :
      QuarterAt zeros (cell o hu j) (quarterAtRank r.before r.header o hu j) := by
    obtain ⟨small,lft,rgt⟩ := ops o u hu j
    have e := quarterRank (a := r.before) (q := x.h) (o := o) (i := j) (zeros := zeros) hu tag small lft rgt
    rw [AtRank,dif_neg (Nat.not_lt.mpr hu)] at e
    exact e
  let u (b : Bool) := Width.child t h b
  have hu (b : Bool) : 2 ≤ (u b).val := by simp only [u,Width.child]; omega
  let j (b : Bool) : Rank p (u b) := ⟨Width.coord m.val b,Width.fits _ _ h m b⟩
  let f (b : Bool) := quarterAtRank r.before r.header o (hu b) (j b)
  have endpoints (b : Bool) :
      load r.after (Row.quarter.child r.after ptr b) = (f b).node x.h 0 := by
    obtain ⟨live,eq⟩ := link.2 b
    rw [eq]
    exact r.readQuarter tag hist o (hu b) (j b) live
  exact halfRank (child := f) (s := r.after) (ptr := ptr) (o := o) (i := m) h tag
    (fun b => atQ (u b) (hu b) (j b)) (endpoints false) (endpoints true)

theorem halfAtRank (a : r.AtOffer x v i) {h : t.val < 2} (link : r.linked o h m ptr) :
    ∃ f, AtRank x.h (physicalZeros x.sk x.h p) o t m f ∧
      load v (ptr+24) = f.node x.h (degree r.before 0) := by
  refine ⟨_,a.linkedRank link,?_⟩
  obtain ⟨k,mem,eq⟩ := link.1
  rw [eq]
  exact (a.cache (halfSlot (r.owner o) ⟨t.val,h⟩ k)).mark.symm.trans
    (a.real.2.1.halfStored a.real.1 mem).2.1

theorem quarterAt (a : r.AtOffer x v i) {h : 2 ≤ t.val}
    (mem : r.quarter o h m ∈ r.kept) :
    let Q := addrOf (r.quarter o h m)
    (∃ f, AtRank x.h (physicalZeros x.sk x.h p) o t m f ∧
      load v (Q+24) = f.node x.h (degree r.before 1)) ∧
      (v.getWord32 (Q+48)).toNat = (cell o h m).2.val := by
  obtain ⟨small,lft,rgt⟩ := r.realOperands a.real o t h m
  have rank := quarterRank (a := r.before) (q := x.h) (o := o) (i := m)
    (zeros := physicalZeros x.sk x.h p) h a.real.1 small lft rgt
  have keep := a.cache (r.quarter o h m)
  unfold Snapshot.quarter at mem
  obtain ⟨_,mark,nonce⟩ := a.real.2.1.quarterStored a.real.1 mem
  exact ⟨⟨_,rank,keep.mark.symm.trans mark⟩,(congrArg BitVec.toNat keep.nonce).trans nonce⟩

#print axioms linkedRank
#print axioms halfAtRank
#print axioms quarterAt
end Snapshot.AtOffer
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
