import Uniform2752NonceMixedRoot
import Uniform2752NonceMixedSeek
import Uniform2752NonceFocusedInput
import Uniform2752NonceBeforeOperands
import Uniform2752NonceVisitMembers

/-! Synthetic operands before any successful return. See NonceMixedRoot2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf RiscvZkvm.Rv64
open Uniform2752.Reader.PM
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (height)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (LocalSeek)
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

theorem syntheticQuarter {p : P} {b : MachineState} {H : BitVec 64} {y : ℕ}
    (r : LocalSeek p y b) (tag : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header p H) (g : Hash)
    (o : Owner p) {t : Fin 6} (ht : 2 ≤ t.val) (i : Rank p t) :
    AtRank g (Ordered.canonical p) o t i (quarterAtRank b H o ht i) := by
  let c := (cell o ht i).1
  have bound : c.val < 4*(height p).count := by
    have h : c.val < 4*Physical.owners p := c.isLt
    rw [numOwners] at h
    exact h
  let a := _root_.Alias29.U2752.Signer.MenuMiss.row o.val ((t.val-2)/2) ((t.val-2)%2)
  have L : a = _root_.Alias29.U2752.Signer.Scan.Row2.dst .labels (2*c.val) := (quarterAddresses o.val t.val).1
  have R : a+32 = _root_.Alias29.U2752.Signer.Scan.Row2.dst .labels (2*c.val+1) := (quarterAddresses o.val t.val).2
  have l : (quarterAtRank b H o ht i).left = _root_.Alias29.U2752.Signer.MenuChain.zero := by
    change _root_.Alias29.U2752.Signer.MenuChain.load b a = _
    rw [L,r.zeros (2*c.val) (by omega)]
  have u : (quarterAtRank b H o ht i).right = _root_.Alias29.U2752.Signer.MenuChain.zero := by
    change _root_.Alias29.U2752.Signer.MenuChain.load b (a+32) = _
    rw [R,r.zeros (2*c.val+1) (by omega)]
  exact quarterRank ht tag (by rw [u]; decide) (by rw [l]; rfl) (by rw [u]; rfl)

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid OrdinaryRows)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (halfFill)
open MenuRisk (Width)
variable {x : Paid} {a b s v : MachineState} {H ptr : BitVec 64} {y : ℕ}
  {g : Hash} {t : Fin 6}

theorem physicalQuarter (rows : OrdinaryRows x a) (tag : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header x.p H)
    (o : Owner x.p) (ht : 2 ≤ t.val) (i : Rank x.p t) :
    AtRank x.h (physicalZeros x.sk x.h x.p) o t i (quarterAtRank a H o ht i) := by
  let r : Snapshot x.p := ⟨height x.p,snapshotSize x.p,a,a,H,∅⟩
  obtain ⟨small,l,u⟩ := r.beforeOperands rows o t ht i
  exact quarterRank ht tag small l u

noncomputable def childFill {p : P} (a : MachineState) (H : BitVec 64)
    (o : Owner p) (ht : t.val < 2) (i : Rank p t) (j : Bool) :=
  quarterAtRank a H o (t := Width.child t ht j) (by simp only [Width.child]; omega)
    (branchIndex ht i j)

variable (rows : OrdinaryRows x a) (r : LocalSeek x.p y b) (tag : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header x.p H)
    (same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (Ordered.canonical x.p) g)
include rows r tag same

theorem mixedQuarter (o : Owner x.p) (ht : 2 ≤ t.val) (i : Rank x.p t) :
    (quarterAtRank a H o ht i).node x.h 0 = (quarterAtRank b H o ht i).node g 0 :=
  mixedNode same (physicalQuarter rows tag o ht i) (syntheticQuarter r tag g o ht i) 0 (by decide)

theorem mixedHalf (o : Owner x.p) (ht : t.val < 2) (i : Rank x.p t)
    (left : (halfFill s H o.val ⟨t.val,ht⟩ ptr).left = (childFill a H o ht i false).node x.h 0)
    (right : (halfFill s H o.val ⟨t.val,ht⟩ ptr).right = (childFill a H o ht i true).node x.h 0)
    (l : (halfFill v H o.val ⟨t.val,ht⟩ ptr).left = (halfFill s H o.val ⟨t.val,ht⟩ ptr).left)
    (u : (halfFill v H o.val ⟨t.val,ht⟩ ptr).right = (halfFill s H o.val ⟨t.val,ht⟩ ptr).right) :
    (halfFill s H o.val ⟨t.val,ht⟩ ptr).node x.h 0 =
    (halfFill v H o.val ⟨t.val,ht⟩ ptr).node g 0 ∧
    AtRank g (Ordered.canonical x.p) o t i (halfFill v H o.val ⟨t.val,ht⟩ ptr) := by
  have hi (j : Bool) : 2 ≤ (Width.child t ht j).val := by simp only [Width.child]; omega
  have eq (j : Bool) : (childFill a H o ht i j).node x.h 0 =
      (childFill b H o ht i j).node g 0 :=
    mixedQuarter rows r tag same o (hi j) (branchIndex ht i j)
  have site : AtRank g (Ordered.canonical x.p) o t i (halfFill v H o.val ⟨t.val,ht⟩ ptr) := by
    refine halfRank (child := childFill b H o ht i) ht tag ?_
      (l.trans (left.trans (eq false))) (u.trans (right.trans (eq true)))
    intro j
    have h := syntheticQuarter r tag g o (hi j) (branchIndex ht i j)
    rw [AtRank,dif_neg (Nat.not_lt.mpr (hi j))] at h
    exact h
  refine ⟨mixedNode same
    (halfRank (s := s) (ptr := ptr) (child := childFill a H o ht i) ht tag ?_ left right)
    site 0 (by decide),site⟩
  intro j
  have h := physicalQuarter rows tag o (hi j) (branchIndex ht i j)
  rw [AtRank,dif_neg (Nat.not_lt.mpr (hi j))] at h
  exact h

#print axioms syntheticQuarter
#print axioms physicalQuarter
#print axioms mixedQuarter
#print axioms mixedHalf
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
