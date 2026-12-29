import SignOwnerHitEntry
import SignOwnerOfferLoop

/-! Execute the first-pass root branch and the actual offer callback.
Use the same endpoint for the composable execution and the evaluated
instruction count, cycle charge and number of HASH blocks. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word loc Kept)
open Lazy (source peer frame_nat)
open Attached.Route (WalkFrame OwnerInputs)
open OwnerOffer
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t u v w : MachineState} {i j k n m r : Nat}
  {d : Nat → Nat} {q : Hash} {a : BitVec 256}

def Evaluated (q : Hash) (s t : MachineState) (steps cycles blocks : Nat) :=
  ∀ fuel, evalWithAnswerFn q (Riscv.execute image (fuel+steps) s) =
    (evalWithAnswerFn q (Riscv.execute image fuel t)).charge cycles blocks

def PaidCost (q : Hash) (s t : MachineState) :=
  let a := q (query s)
  ∃ i o, i ≤ o ∧ o ≤ 12395 ∧ (¬ Callback.drawn s a → o ≤ 268) ∧
    (Callback.drawn s a → o ≤ 3695 + 20*(OfferZero.selected (Callback.index a)).1) ∧
    Evaluated q s t i o 1

inductive Dispatch (h : Height) (q : Hash) (s t : MachineState) : Prop
  | empty (none : count s = 0) (tail : Steps image (offer h s) 5 5 t)
      (back : Callback.Back (treeOf h) t 0) (base : t.getReg .x2 = s.getReg .x2)
      (snap : regs t = regs s) (mem : t.mem = s.mem) (cost : Evaluated q s t 6 6 0)
  | paid (more : count s ≠ 0) (tail : RingRows.Run q (offer h s) t 1)
      (done : Callback.Done (treeOf h) (offer h s) t (q (query (offer h s))))
      (cost : PaidCost q s t)

theorem RootHit.dispatch (x : RootHit h s d) (ctrl : s.getReg .x3 = 0x100000)
    (link : s.getMem 0x100000 = h.link) (tab : OfferZero.Table s) (q : Hash) :
    ∃ t, Dispatch h q s t := by
  have pc : (offer h s).pc = (treeOf h).base := rfl
  have ra : (offer h s).getMem 0x100000 = (treeOf h).link := link.trans (tree_link h).symm
  by_cases none : count s = 0
  · obtain ⟨t,run,here,tag,base,snap,mem⟩ := exhausted pc ctrl ra none
    refine ⟨_,.empty none run ⟨here,tag⟩ base snap mem ?_⟩
    intro fuel
    have exec : Steps image s 6 6 t := x.branch.trans run
    rw [exec.execute,evalWithAnswerFn_map]
  · obtain ⟨t,i,o,tail,done,io,bound,miss,hit,exec⟩ :=
      Callback.issued_bounded pc ctrl ra x.ready.active.base none x.valid tab q
    refine ⟨_,.paid none tail done ⟨i+1,o+1,by omega,by omega,?_,?_,?_⟩⟩
    · intro no
      have := miss no
      omega
    · intro yes
      have used : o ≤ 3694 + 20*(OfferZero.selected (Callback.index (q (query s)))).1 := hit yes
      omega
    · intro fuel
      rw [← Nat.add_assoc,x.branch.execute,evalWithAnswerFn_map,exec,charge_charge,Nat.add_comm 1 o]

theorem Dispatch.run (x : RootHit h s d) (r : Dispatch h q s t) :
    RingRows.Run q s t (VisitData.offerFee s) := by
  unfold VisitData.offerFee
  cases r with
  | empty none tail =>
    rw [if_pos none]
    exact .steps (x.branch.trans tail)
  | paid more tail =>
    rw [if_neg more]
    exact .trans (.steps x.branch) tail

theorem Dispatch.cost (r : Dispatch h q s t) :
    ∃ i o, i ≤ o ∧ o ≤ 12395 ∧ Evaluated q s t i o (VisitData.offerFee s) := by
  unfold VisitData.offerFee
  cases r with
  | empty none _ _ _ _ _ bill =>
    rw [if_pos none]
    exact ⟨6,6,le_rfl,by decide,bill⟩
  | paid more _ _ bill =>
    rw [if_neg more]
    obtain ⟨i,o,io,lim,_,_,eq⟩ := bill
    exact ⟨i,o,io,lim,eq⟩

#print axioms RootHit.dispatch
#print axioms Dispatch.run
#print axioms Dispatch.cost
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
