import R9aOrders2752

/-! See R9aOwner2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Reader.Replay
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark pick)
open Uniform2752.SignRows (Stages AddressStages)
open Scan.TargetStages (S visit model launch ownerStart Covers C R)
variable {sk : SecretKey} {m : Message} {h : Hash} {p : Place}
  {sa : Salt} {a : BitVec 256} {retained : Place → Bool} {mark : Mark}

open ShrincsGolf.Riscv
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.PhysSelect (addrEq)

theorem excludes_of_picked (rows : PickedOrders sk m mark h retained)
    (word : ℕ → BitVec 256) (salt : ℕ → Salt) (i : ℕ) (p : Place) (f : Stage)
    (hit : pick mark (word i) = some p)
    (fail : ∃ v, pick mark (word i) = some v ∧
      evalWithAnswerFn h (visit sk m (salt i) (word i) v) = Sum.inl f) :
    ∀ v, addrEq f v p → retained v = false := by
  obtain ⟨D,_,cover⟩ := Scan.TargetStages.enlarge ∅
  have rf := paid_replay sk m mark (initialState sub .sign (sk,m)) cover
  have out := (plan mark word salt rf rows.owner rows.positive).excludes i p f hit
  refine out ?_
  change ∃ v, pick mark (word i) = some v ∧
    evalWithAnswerFn h ((paidModel sk m mark).visit (salt i) (word i) v) = Sum.inl f
  obtain ⟨q,hq,stop⟩ := fail
  refine ⟨q,hq,?_⟩
  rw [paid_visit sk m (salt i) hq]
  exact stop

def planOfPicked (rows : PickedOrders sk m mark h retained)
    (word : ℕ → BitVec 256) (salt : ℕ → Salt) : Plan where
  mark := mark
  word := word
  retained := retained
  failed i f := ∃ p, pick mark (word i) = some p ∧
    evalWithAnswerFn h (visit sk m (salt i) (word i) p) = Sum.inl f
  excludes := excludes_of_picked rows word salt

theorem planOfPicked_failed (rows : PickedOrders sk m mark h retained)
    (word : ℕ → BitVec 256) (salt : ℕ → Salt) (i : ℕ) (f : Stage) :
    (planOfPicked rows word salt).failed i f ↔ ∃ p, pick mark (word i) = some p ∧
      evalWithAnswerFn h (visit sk m (salt i) (word i) p) = Sum.inl f := Iff.rfl

#print axioms planOfPicked

#print axioms excludes_of_picked
#print axioms planOfPicked_failed
end Alias29.U2752.SignerLog.Reader.Replay
end
