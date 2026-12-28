import Uniform2752JoinTipLabels
import Uniform2752JoinArrays

/-! The emitted leaf is a child array for its parent's right_out code.
Since both replay lists coincide at a leaf, all pointers refer to their
original slot. The parent compares the stored labels modulo one. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinClean (scan)
open Uniform2752.JoinStore Uniform2752.JoinBatch
open Uniform2752.JoinPackets (Body)
open JoinRecover (Child)
open JoinAction (ChildOutput)
open TopHash (start)
open TopBatch (tips tips_length)
open RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

local instance bodyEq : DecidableEq Body := Classical.typeDecidableEq _

private theorem tips_get (a n i : Nat) (hi : i < (tips a n).length) :
    (tips a n)[i] = a+32*i := by
  induction n generalizing a i with
  | zero => simp [tips] at hi
  | succ n ih =>
    cases i with
    | zero => simp [tips]
    | succ i =>
      simp only [tips,List.length_cons] at hi
      simp only [tips,List.getElem_cons_succ]
      rw [ih _ _ (by omega)]
      omega

private theorem same_cells {X : Type} [DecidableEq X] (A : List X) :
    cells A A = A := by
  have e : A.filter (fun x => decide (x ∉ A)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨mem,no⟩ := List.mem_filter.mp hx
    exact of_decide_eq_true no mem
  rw [cells,e,List.append_nil]

theorem same_addresses {X : Type} [DecidableEq X] (a : Nat) (A : List X) (h : A.Nodup) :
    addresses a A A = tips a A.length := by
  apply List.ext_getElem
  · simp [addresses,refs,tips_length]
  intro i hi hj
  have lt : i < A.length := by simpa only [tips_length] using hj
  rw [tips_get _ _ _ hj]
  simp only [addresses,refs,List.getElem_map,first_ref A A h i lt]

variable {s : MachineState} {d n cap j : Nat} {q : Hash} {l : Layer}
  {T : Tree} {f : Tree.Prepare}

def child (a : Nat) (unique : Uniform2752.JoinClean.Unique T f (table q) j (.leaf cap)) :
    Child where
  start := a
  first := entries T f q j cap
  batch := entries T f q j cap
  value := (scan T f).read (table q) j
  safe := by
    have ok := clean unique (le_refl cap)
    refine ⟨?_,ok,ok⟩
    intro x hx y hy eq
    rw [List.mem_append,or_self] at hx hy
    exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ ok)).mp ok x hx y hy eq

theorem handoff (hl : T.layer = layer l) (shape : fits T.layer j (.leaf cap) = true)
    (unique : Uniform2752.JoinClean.Unique T f (table q) j (.leaf cap))
    (r : Live T f q l j cap n s) (le : n ≤ cap) (labels : Labels s n) (b : Buffer s cap d) :
    ∃ t, Run q s t ((cap-n)*blocks l) ∧
      (∃ v, Preserved s v ∧ Live T f q l j cap cap v ∧ Sent l v t cap d) ∧
      ChildOutput t d (child (start s).toNat unique) 1 ∧
      Values t (start s).toNat ((scan T f).read (table q) j) (entries T f q j cap) := by
  obtain ⟨v,path,keep,last,ok⟩ := fill hl shape unique r le labels
  have moved := b.move r.layout keep (by rw [← r.count]; omega)
  obtain ⟨t,k,go,_,out,values⟩ := send last moved
  have size : (entries T f q j cap).length = cap := by rw [entries,List.length_map,List.length_range]
  have nd := List.Nodup.of_map _ (clean unique (le_refl cap))
  refine ⟨t,path.trans (.steps go),⟨v,keep,last,out⟩,⟨?_,?_⟩,?_⟩
  · dsimp only [child]
    rw [same_addresses _ _ nd,size,← keep.startEq]
    exact out.data
  · intro i hi
    dsimp only [JoinAction.slots,child] at hi
    rw [same_cells,size] at hi
    rw [Nat.mod_one]
    have e := ok.sent moved out i hi
    rw [keep.startEq] at e
    exact e
  · rw [← keep.startEq];exact values

#print axioms same_addresses
#print axioms handoff
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
