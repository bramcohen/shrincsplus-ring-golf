import SignLogLowerReturnResult2752

/-! Bounds on both limbs and the tip nonce of the actual selected pairs.
See docs/reduction/SignLogA5RecordBounds2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer lower)
open Signer.Scan.Attached.Route (row depth HeadTrail)
open SignerLog.Scan.TargetStages.Retry.A5 (wireIndex)
open LowerFrames (w count)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

variable {l : Layer} {I : Inputs} {H G : Heap} {s t : MachineState} {j : ℕ}

def RecordOK (l : Layer) (j : ℕ) (r : Rec) : Prop :=
  Signer.Scan.HT3.value r.lo r.hi < 131 * 2^120 ∧
    (count l / 2 ≤ j → r.left.toNat < Wire.leafNonceR (wireIndex l) ∧
      Signer.Scan.HT3.value r.lo r.hi < 131 * 2^HeadTrail.width (wireIndex l))

def RecordsOK (l : Layer) (H : Heap) : Prop :=
  ∀ j, ∀ r ∈ (H.frame j).recs, RecordOK l j r

theorem packed_bound (a x y : Word) (d : ℕ) (hd : d = 55 ∨ d = 56) :
    Signer.Scan.HT3.value a ((rv64_remu y 131 <<< d) ||| ((x <<< (64-d)) >>> (64-d))) <
      131 * 2^(64+d) := by
  have md : ((x <<< (64-d)) >>> (64-d)).toNat < 2^d := by
    rw [bv_shl_shr_toNat x (64-d) (by omega), show 64 - (64-d) = d by omega]
    exact Nat.mod_lt _ (by positivity)
  have dg : (rv64_remu y 131).toNat = y.toNat % 131 := rfl
  have small : (rv64_remu y 131).toNat <<< d < 2^64 := by
    rw [dg, Nat.shiftLeft_eq]
    rcases hd with rfl | rfl <;> omega
  have low : a.toNat < 2^64 := a.isLt
  rw [Signer.Scan.HT3.value, BitVec.or_comm, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    Nat.mod_eq_of_lt small, nat_lor_eq_add_of_shift md, dg]
  rcases hd with rfl | rfl <;> omega

theorem tip_capacity (ht : count l / 2 ≤ j) (hi : j < count l) :
    capacity l j = Wire.leafNonceR (wireIndex l) := by
  cases l <;> simp only [count, LowerFrames.choose] at ht hi <;>
    simp only [capacity,schedule] <;> split_ifs <;> first | omega | rfl

theorem tip_payload (a : TipAt l I H s) (v : BitVec 256) (lab flag : BitVec 32) :
    RecordOK l H.active (tipRec l v ((w H.top.recs.length).truncate 32) lab flag) := by
  have room := a.room
  rw [tip_capacity a.tip a.here.active.2] at room
  have nonce : ((w H.top.recs.length).truncate 32).toNat < Wire.leafNonceR (wireIndex l) := by
    have cap : Wire.leafNonceR (wireIndex l) ≤ 8 := by cases l <;> decide
    rw [LowerFrames.w, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : H.top.recs.length < 2^64),
      Nat.mod_eq_of_lt (by omega : H.top.recs.length < 2^32)]
    exact room
  have d : Signer.Scan.Attached.Route.LowerCall.Tip.bits l = 55 ∨ Signer.Scan.Attached.Route.LowerCall.Tip.bits l = 56 := by cases l <;> decide
  have labBound := packed_bound (v.extractLsb' 0 64) (v.extractLsb' 64 64)
    (v.extractLsb' 128 64) (Signer.Scan.Attached.Route.LowerCall.Tip.bits l) d
  have eq : HeadTrail.width (wireIndex l) = 64 + Signer.Scan.Attached.Route.LowerCall.Tip.bits l := by cases l <;> rfl
  refine ⟨lt_of_lt_of_le labBound ?_, fun _ => ⟨nonce, ?_⟩⟩
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [eq]
    exact labBound

theorem pair_payload (join : H.active < count l / 2) (li ri : ℕ)
    (v : BitVec 256) (m : ℕ) (flag : BitVec 32) :
    RecordOK l H.active (pairRec l H li ri v m flag) :=
  ⟨packed_bound (v.extractLsb' 0 64) (v.extractLsb' 64 64) (v.extractLsb' 128 64)
    56 (.inr rfl), fun e => False.elim (Nat.not_le_of_gt join e)⟩

theorem edit_payload {rs : List Rec} {f : Rec → Rec} (keep : ∀ r, RecordOK l j r → RecordOK l j (f r))
    (old : ∀ r ∈ rs, RecordOK l j r) (o : Option ℕ) :
    ∀ r ∈ (match o with
      | none => rs
      | some i => rs.set i (f (rs.getD i ⟨0,0,0,0,0,0⟩))), RecordOK l j r := by
  cases o with
  | none => exact old
  | some i =>
    intro r m
    change r ∈ rs.set i (f (rs.getD i ⟨0,0,0,0,0,0⟩)) at m
    by_cases hi : i < rs.length
    · rcases List.mem_or_eq_of_mem_set m with mem | eq
      · exact old r mem
      · rw [eq]
        simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact keep _ (old _ (List.getElem_mem hi))
    · rw [List.set_eq_of_length_le (by omega)] at m
      exact old r m

theorem RecordsOK.tipped (ok : RecordsOK l H) (a : TipAt l I H s)
    (v : BitVec 256) (tw : Option ℕ) : RecordsOK l (H.tipped l v tw) := by
  intro j r mem
  change r ∈ ((Function.update H.frame H.active (tipFrame l H v tw)) j).recs at mem
  by_cases e : j = H.active
  · subst j
    rw [Function.update_self] at mem
    unfold tipFrame at mem
    rcases List.mem_append.mp mem with m | m
    · exact edit_payload (f := Rec.flagged) (fun _ h => h) (ok H.active) tw r m
    · rw [List.mem_singleton.mp m]
      exact tip_payload a v _ _
  · rw [Function.update_of_ne e] at mem
    exact ok _ _ mem

theorem RecordsOK.matched (ok : RecordsOK l H) (join : H.active < count l / 2)
    (li ri : ℕ) (v : BitVec 256) (tw : Option ℕ) : RecordsOK l (H.matched l li ri v tw) := by
  intro j r mem
  change r ∈ ((Function.update H.frame H.active (matchedFrame l H li ri v tw)) j).recs at mem
  by_cases e : j = H.active
  · subst j
    rw [Function.update_self] at mem
    unfold matchedFrame at mem
    rcases List.mem_append.mp mem with m | m
    · exact edit_payload (f := Rec.flagged) (fun _ h => h) (ok H.active) tw r m
    · rw [List.mem_singleton.mp m]
      exact pair_payload join li ri v _ _
  · rw [Function.update_of_ne e] at mem
    exact ok _ _ mem

theorem RecordsOK.appended (ok : RecordsOK l H) (join : H.active < count l / 2)
    (li ri : ℕ) (v : BitVec 256) : RecordsOK l (H.appended l li ri v) := by
  intro j r mem
  change r ∈ ((Function.update H.frame H.active (appendedFrame l H li ri v)) j).recs at mem
  by_cases e : j = H.active
  · subst j
    rw [Function.update_self] at mem
    unfold appendedFrame at mem
    rcases List.mem_append.mp mem with m | m
    · exact edit_payload (f := fun a => a.linked (recAddr l H.active H.top.recs.length))
        (fun _ h => h) (ok H.active) (tagIdx H.top (H.label l v)).getLast? r m
    · rw [List.mem_singleton.mp m]
      exact pair_payload join li ri v _ _
  · rw [Function.update_of_ne e] at mem
    exact ok _ _ mem

theorem RecordsOK.restate (ok : RecordsOK l H) (st : ℕ) (cu : BitVec 32) :
    RecordsOK l (H.restate st cu) := by
  intro j r mem
  rw [restate_recs] at mem
  exact ok _ _ mem

theorem RecordsOK.rowStep (ok : RecordsOK l H) (i : ℕ) (L : Ledger) :
    RecordsOK l (rowNext l H i L).H := by
  unfold rowNext
  split <;> exact ok.restate _ _

theorem RecordsOK.rootStep (ok : RecordsOK l H) (L : Ledger) :
    RecordsOK l (rootNext l H L).H := by
  unfold rootNext
  split <;> exact ok.restate _ _

theorem RecordsOK.step {c : Config} (ok : RecordsOK l c.H) (h : Hash)
    (live : Live l I c s) (go : c.phase ≠ .stopped) : RecordsOK l (succ l I h c).H := by
  have pr := live.1.1
  obtain ⟨H, ph, L⟩ := c
  cases ph with
  | seek =>
    show RecordsOK l (seekNext l H L).H
    unfold seekNext
    split <;> exact ok
  | tip =>
    have ta := TipAt.of_case pr.1 pr.2.1 pr.2.2
    exact ok.tipped ta _ _
  | row =>
    show RecordsOK l (if 2 ≤ H.active then rowNext l H (H.curIdx l) L else rootNext l H L).H
    split
    · exact ok.rowStep _ _
    · exact ok.rootStep _
  | matched li ri =>
    have a : MatchAt l I H s li ri := pr
    show RecordsOK l (matchedNext l I h H li ri L).H
    unfold matchedNext
    split
    · exact ok.matched a.join li ri _ _
    · split
      · exact ok.appended a.join li ri _
      · exact ok
  | resume n =>
    show RecordsOK l (if 4 ≤ H.active then rowNext l H.popped 0 L else rootNext l H.popped L).H
    have pop : RecordsOK l H.popped := ok
    split
    · exact pop.rowStep _ _
    · exact pop.rootStep _
  | stopped => exact absurd rfl go

theorem Produced.records (made : Produced l I G) : RecordsOK l G := by
  induction made with
  | empty => intro j r m; exact absurd m List.not_mem_nil
  | step h _ live go ih => exact RecordsOK.step ih h live go

/-- Read the same slot through the selected return, including its +16 word. -/
theorem read_payload (ok : RecordsOK l H) (hit : RootHit l I H s) (vt : View s t)
    {a : Word} (slot : Slot l H j a) :
    Signer.Scan.HT3.value (t.getMem a) (t.getMem (a+8)) < 131 * 2^120 ∧
      (count l / 2 ≤ j → (Signer.Scan.Lower.nonce t a).toNat < Wire.leafNonceR (wireIndex l) ∧
        Signer.Scan.HT3.value (t.getMem a) (t.getMem (a+8)) <
          131 * 2^HeadTrail.width (wireIndex l)) := by
  obtain ⟨q, mem, atq, al, fit⟩ := slot.rec hit.real
  obtain ⟨lo, hi, child⟩ := view_words hit.real vt slot
  have nonce : Signer.Scan.Lower.nonce s a = q.left.zeroExtend 64 :=
    congrArg Prod.fst (rec_children al fit atq)
  have same : Signer.Scan.Lower.nonce t a = Signer.Scan.Lower.nonce s a := by
    rw [Signer.Scan.Lower.nonce, Signer.Scan.Lower.nonce, child]
  rw [lo, hi, atq.lo, atq.hi, same, nonce, BitVec.zeroExtend_eq_setWidth,
    BitVec.toNat_setWidth_of_le (by decide)]
  exact ok j q mem

/-- At the bottom both children are tips. This includes short HT1. -/
theorem bottom_slots (hit : RootHit l I H s) (lk : Links l H) (p : Place) :
    (∃ i, count l / 2 ≤ i ∧ Slot l H i
      (Signer.Scan.Lower.chosen (lower l) (row p l) 0 (pairsOf l p s))) ∧
    (∃ i, count l / 2 ≤ i ∧ Slot l H i
      (Signer.Scan.Lower.sibling (lower l) (row p l) 0 (pairsOf l p s))) := by
  have hr : row p l < leaves l := by
    rw [leaves_limit]
    exact Signer.Scan.Attached.Route.row_bound p l
  have tip := (walk_tip l hr).1
  have even : count l / 2 % 2 = 0 := by cases l <;> decide
  have ws := walk_succ l (row p l) 0
  have low : count l / 2 ≤ 2 * walk l (row p l) 1 := by omega
  have cs := chain_slots hit lk p (depth p l) le_rfl
  rw [show depth p l + 1 - depth p l = 1 by omega] at cs
  have one : ∃ i, count l / 2 ≤ i ∧ Slot l H i (pairsOf l p s 0).1 :=
    ⟨_, low, cs.1⟩
  have two : ∃ i, count l / 2 ≤ i ∧ Slot l H i (pairsOf l p s 0).2 :=
    ⟨_, Nat.le_trans low (Nat.le_succ _), cs.2⟩
  unfold Signer.Scan.Lower.chosen Signer.Scan.Lower.sibling
  split_ifs
  · exact ⟨one,two⟩
  · exact ⟨two,one⟩

#print axioms packed_bound
#print axioms tip_capacity
#print axioms tip_payload
#print axioms pair_payload
#print axioms edit_payload
#print axioms RecordsOK.tipped
#print axioms RecordsOK.matched
#print axioms RecordsOK.appended
#print axioms RecordsOK.restate
#print axioms RecordsOK.rowStep
#print axioms RecordsOK.rootStep
#print axioms RecordsOK.step
#print axioms Produced.records
#print axioms read_payload
#print axioms bottom_slots
end Alias29.U2752.LogHeap.Logical.Traverse

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Alias29.U2752.Signer.Scan
open Attached (Layer lower)
open Attached.Route (row depth)
open Alias29.U2752.LogHeap.Logical (pairsOf trail_pairs trail_move view_words sibling_slot chosen_slot)
open Alias29.U2752.LogHeap.Logical.Traverse (read_payload bottom_slots)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

theorem recordBounds (p : Place) (l : Layer) : RecordBounds p l := by
  intro I G t _ made won
  obtain ⟨s, hit, vt⟩ := won.view
  have ok := made.records
  have tr := trail_pairs p hit won.links
  have moved := trail_move tr vt.1 vt.2.1 (by
    intro j hj
    obtain ⟨i,sl⟩ := chosen_slot hit won.links p (j := j+1) (by omega)
    exact (view_words hit.real vt sl).2.2)
  obtain ⟨⟨i, lo, chosen⟩, ⟨k, lo', sibling⟩⟩ := bottom_slots hit won.links p
  refine ⟨pairsOf l p s, ⟨moved.left,moved.right,moved.trail,won.digits⟩,
    ((read_payload ok hit vt chosen).2 lo).1, ((read_payload ok hit vt sibling).2 lo').2, ?_⟩
  intro j hj
  have rowEq : PathWire.row p (lower l) = row p l := by cases l <;> rfl
  have dep : depth p l = PathWire.count (PathWire.profile p) (lower l) := by
    unfold depth
    rw [← rowEq]
    exact PathWire.lower_count p _
  have hidx : PathWire.count (PathWire.profile p) (lower l) - (j+1) + 1 ≤ depth p l := by omega
  obtain ⟨idx,sl⟩ := sibling_slot hit won.links p hidx
  unfold PathWire.lowerNode
  rw [rowEq]
  exact (read_payload ok hit vt sl).1

#print axioms recordBounds
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
