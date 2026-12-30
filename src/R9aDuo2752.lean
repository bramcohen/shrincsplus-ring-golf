import R9aRanges2752
import SignLogA5OfferReads2752
import SignLogA5PairSide2752
import SignLogA5HeapMiss2752

/-! See R9aTraversal2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark pick)
open Alias29.U2752.Signer.Scan
open Attached.Route (height)
open Tickets (BothSeeks Openable)
open Alias29.Images.FieldTree (Node)

structure Duo where
  h : Hash
  p : Place
  v : MachineState
  y : ℕ
  sa : Salt
  sb : Salt
  a : BitVec 256
  b : BitVec 256

def Duo.caller (x : Duo) := OwnerFinish.tree (PathWire.owner (PathWire.profile x.p))

theorem Duo.rootTree_eq (x : Duo) : rootTree (height x.p) = x.caller := by
  unfold height Duo.caller PathWire.owner PathWire.profile Stores.profileNumber
  by_cases a : x.p.2.1.val < 960 <;> by_cases b : x.p.2.2.2.val < 312 <;>
    simp only [a,b,if_true,if_false] <;> rfl

theorem Duo.missPC (x : Duo) : (height x.p).miss = x.caller.pc 55 := by
  unfold height Duo.caller PathWire.owner PathWire.profile Stores.profileNumber
  by_cases a : x.p.2.1.val < 960 <;> by_cases b : x.p.2.2.2.val < 312 <;>
    simp only [a,b,if_true,if_false] <;> rfl

structure Starting (x : Duo) (u w : MachineState) : Prop where
  run : BothSeeks x.h x.v x.p x.y x.sa x.sb x.a x.b u w
  held : Held u w u w
  offers : OfferAt x.p u ∧ OfferAt x.p w
  context : Live.Context (height x.p) x.p u w
  openings : Openable x.p x.a x.sa u ∧ Openable x.p x.b x.sb w

variable {sk : SecretKey} {m : Message} {h : Hash} {p : Place} {mark : Mark}
    {a b : BitVec 256}

theorem startingOfReturned {pair : Node × Node} {tree : MachineState}
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (boot : LogCap.BootProof.Returned sk m h pair tree)
    (sa sb : Salt) (l : pick mark a = some p) (r : pick mark b = some p) :
    ∃ u w, Starting ⟨InstalledRows.mask p h,p,evalWithAnswerFn h (launch sk m),
      ((S sk m sa a).r1 h p).2.2,sa,sb,a,b⟩ u w := by
  obtain ⟨u,w,run⟩ := Tickets.fromReturned root boot sa sb l r
  refine ⟨u,w,run,run.held (Tickets.launchCounts root boot),run.offers l,
    run.context l,run.openable (Tickets.launchBank root boot) ?_ ?_⟩
  all_goals
    obtain ⟨frame,room,safe,span⟩ := boot.boot
    have top := owner_startup frame room span
    rw [(frame.front room safe span root).2.launch_eq.1]
  · exact Tickets.admissibleAt top sa _ l
  · exact Tickets.admissibleAt top sb _ r

def Traversal : Prop := ∀ {x : Duo} {u w : MachineState}, Starting x u w →
  pairBudget x.h x.p u w 666311421 (CYCLE_LIMIT - 33688580)

#print axioms Duo.caller
#print axioms Traversal

#print axioms Duo.rootTree_eq
#print axioms Duo.missPC
#print axioms startingOfReturned
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
