import SignOwnerPairVisit

/-! Statement and proofs; built by the lead before landing.

The continuation after the first pair receives, besides the fit of the measured prefix, the bound
on the lower debit `j` that the paid visit already carries. The plan can then reserve the
callback credits against the total allowance, instead of against the prefix alone. -/
namespace Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Attached
open Attached.Route (AfterPair Retry Ring)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price menuPrice seekPrice

variable {entry tree old s d w v t : MachineState} {q : Hash} {mark : Mark}
  {p : Place} {n b j i limit cap : Nat} {st : St} {a : BitVec 256}
  {post : MachineState → Prop} {model : PaidLoop St (BitVec 256)}

/-- The pair continuation with the lower debit bounded by `cap`. -/
def PairFinishAt (q : Hash) (entry tree old s : MachineState) (mark : Mark)
    (p : Place) (n b : Nat) (st : St) (a : BitVec 256) (post : MachineState → Prop)
    (limit cap : Nat) :=
  ∀ d w v t j i, j ≤ cap →
    PairVisit q entry tree old s d w v t mark p n b a j i limit →
    Plan q entry tree old s d t mark p n b st post (j + seekPrice p + i) 722181 limit

theorem from_pair_bounded (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old)
    (data : Data entry tree old mark) (hit : AttachedEntry entry q old d n b a p)
    (ring : Ring region old d p n b w)
    (path : Path q s w j) (fits : j + seekPrice p + 99 ≤ limit) (hj : j ≤ cap)
    (finish : PairFinishAt q entry tree old s mark p n b st a post limit cap) :
    Piece image q post w (limit-j) := by
  apply from_seek live data ring path fits (Prefix.pair entry mark)
  intro v t i seek loaded pair ctx credit bound tail reached
  exact finish d w v t j i hj ⟨hit,path,fits,seek,loaded,pair,ctx,credit,bound,tail,reached⟩

/-- The allowance for the longer owner prefix, with the lower debit bound passed on. -/
def PairDutiesBounded (z : MachineState) (q : Hash) (mark : Mark)
    (model : PaidLoop St (BitVec 256)) :=
  ∀ n b st old, Live z q mark (inv z q mark) (n+1) (b+1) st old →
    let i := 2^25 - (n+1)
    let a := q (SaltWire.index z q i)
    let limit := model.charge n b st a - 1
    let post := after z q mark (inv z q mark) n b (model.visit n b st a)
    ∀ p, Digest.select mark st.1 a = some p →
    ∃ w : Work, 1 + (w.total + 3316765) ≤ model.charge n b st a ∧
      ∀ s tree, Paying old s i a p → Data z tree old mark →
        Runs q z tree old mark p n b w ∧
        (∀ t j, j ≤ w.total + 3316765 → Path q s t j →
          (∀ l, Retry z q mark (memory z mark) n b st p l t → post t) ∧
          (∀ d, AttachedEntry z q old d n b a p → Ring region old d p n b t →
            j + seekPrice p + 99 ≤ limit)) ∧
        PairFinishAt q z tree old s mark p n b st a post limit (w.total + 3316765)

theorem remaining_of_pair_bounded (tasks : PairDutiesBounded entry q mark model) :
    Remaining entry q mark model := by
  intro n b st old live i a p selected
  obtain ⟨w,price,work⟩ := tasks n b st old live p selected
  refine ⟨w.budget,by rw [w.price]; exact price,?_⟩
  intro s tree pay start
  obtain ⟨runs,exits,finish⟩ := work s tree pay start
  refine ⟨runs.bodies,?_⟩
  intro t j le path
  rw [w.price] at le
  obtain ⟨retry,fits⟩ := exits t j le path
  exact ⟨retry,fun d hit ring _ => from_pair_bounded live start hit ring path (fits d hit ring) le finish⟩

#print axioms from_pair_bounded
#print axioms remaining_of_pair_bounded
end Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
