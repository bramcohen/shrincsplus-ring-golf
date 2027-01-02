import SignLogHeapSearchDet2752
import SignLogLowerReturnSeek2752

/-! Root bucket progress in the native lower search.
See docs/reduction/SharedRootOfferProgress2752.md. -/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

private def linkValue (x : Word) : ℕ := ((x + 28).truncate 32).toNat

private theorem linkValue_rec {l : Layer} {j k : ℕ} (frame : j < count l) (room : k < capacity l j) :
    linkValue (recAddr l j k) = (lists l j).toNat + 32*k + 28 := by
  have addr := rec_off (off := (28 : Word)) frame room (by decide)
  change (recAddr l j k + 28).toNat = (lists l j).toNat + 32*k + 28 at addr
  have fit := lists_fit (l := l) frame
  unfold linkValue
  rw [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,addr,Nat.mod_eq_of_lt (by omega)]

private theorem tagged_link_order {l : Layer} {j b : ℕ} {F : Frame}
    (frame : j < count l) (room : F.recs.length ≤ capacity l j) :
    (tagged l F j b).Pairwise (fun x y => linkValue x < linkValue y) := by
  rw [tagged_eq,List.pairwise_map]
  unfold tagIdx
  refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.filter _ List.pairwise_lt_range)
  intro x y hx hy order
  have boundX := List.mem_range.mp (List.mem_filter.mp hx).1
  have boundY := List.mem_range.mp (List.mem_filter.mp hy).1
  rw [linkValue_rec frame (boundX.trans_le room),linkValue_rec frame (boundY.trans_le room)]
  omega

def rootPosition (H : Heap) : ℕ × ℕ := ((H.frame 1).step,(H.frame 1).cur.toNat)

def RootPositionLT (a b : Heap) : Prop :=
  (rootPosition a).1 < (rootPosition b).1 ∨
    (rootPosition a).1 = (rootPosition b).1 ∧ (rootPosition a).2 < (rootPosition b).2

def RootPositionLE (a b : Heap) : Prop := RootPositionLT a b ∨ rootPosition a = rootPosition b

theorem RootPositionLT.ne {a b : Heap} (progress : RootPositionLT a b) : rootPosition a ≠ rootPosition b := by
  intro same
  unfold RootPositionLT at progress
  rw [same] at progress
  rcases progress with step | ⟨_,cursor⟩
  · exact (Nat.lt_irrefl _) step
  · exact (Nat.lt_irrefl _) cursor

theorem RootPositionLT.trans {a b c : Heap} (first : RootPositionLT a b) (second : RootPositionLT b c) :
    RootPositionLT a c := by
  unfold RootPositionLT at *
  rcases first with first | ⟨firstStep,firstCur⟩ <;> rcases second with second | ⟨secondStep,secondCur⟩
  · exact .inl (first.trans second)
  · exact .inl (first.trans_le secondStep.le)
  · exact .inl (firstStep.le.trans_lt second)
  · exact .inr ⟨firstStep.trans secondStep,firstCur.trans secondCur⟩

theorem RootPositionLE.trans {a b c : Heap} (first : RootPositionLE a b) (second : RootPositionLE b c) :
    RootPositionLE a c := by
  rcases first with first | first <;> rcases second with second | second
  · exact .inl (first.trans second)
  · exact .inl (by unfold RootPositionLT at *; rwa [← second])
  · exact .inl (by unfold RootPositionLT at *; rwa [first])
  · exact .inr (first.trans second)

theorem RootPositionLE.trans_lt {a b c : Heap} (first : RootPositionLE a b) (second : RootPositionLT b c) :
    RootPositionLT a c := by
  rcases first with progress | same
  · exact progress.trans second
  · unfold RootPositionLT at *
    rwa [same]

namespace Traverse

private theorem root_position_of_same_frame {a b : Heap} (same : a.frame 1 = b.frame 1) : RootPositionLE a b :=
  .inr (by unfold rootPosition; rw [same])

/-- A root row advances either its half-step or its saved link. -/
theorem rootNext_position {l : Layer} {G : Heap} {L : Ledger} (one : G.active = 1)
    (cursor : RootCur l G) (room : (G.frame (G.pa 1)).recs.length ≤ capacity l (G.pa 1)) :
    RootPositionLT G (rootNext l G L).H := by
  have top : G.top = G.frame 1 := by unfold Heap.top; rw [one]
  have pl : G.pa 1 < count l := by
    have := count_four l
    unfold Heap.pa
    omega
  unfold rootNext
  split
  · left
    unfold rootPosition Heap.advanced
    rw [restate_one one,top]
    exact Nat.lt_succ_self _
  next y found =>
    have mem := List.mem_of_head? found
    right
    constructor
    · unfold rootPosition Heap.cursored
      rw [restate_one one,top]
    · change (G.frame 1).cur.toNat < ((G.cursored ((y+28).truncate 32)).frame 1).cur.toNat
      unfold Heap.cursored
      rw [restate_one one]
      by_cases zero : (G.frame 1).cur = 0
      · rw [rootRest_zero zero] at mem
        have nz := (tagged_link pl room mem).2
        rw [zero]
        exact Nat.pos_of_ne_zero (fun h => nz (BitVec.eq_of_toNat_eq h))
      · obtain ⟨U,x,V,split,link⟩ := cursor zero
        rw [rootRest_row pl room zero split link] at mem
        have order := tagged_link_order pl room (b := G.rootTag)
        rw [split,List.pairwise_append] at order
        rw [link]
        exact (List.pairwise_cons.mp order.2.1).1 y mem

private theorem rowNext_keeps_root {l : Layer} {H : Heap} {c : ℕ} {L : Ledger}
    (two : 2 ≤ H.active) : (rowNext l H c L).H.frame 1 = H.frame 1 := by
  have away : 1 ≠ H.active := by omega
  unfold rowNext
  split <;> simp [Heap.advanced,Heap.cursored,restate_frame,away]

/-- The realized successor cannot move the root position backward. -/
theorem succ_root_position {l : Layer} {I : Inputs} {h : Hash} {Offer : Heap → MachineState → Prop}
    {Inv : Heap → Ledger → Prop} {c : Config} {s : MachineState} (r : Real l I Offer Inv c s) :
    RootPositionLE c.H (succ l I h c).H := by
  obtain ⟨H,phase,L⟩ := c
  have bounds := count_four l
  have pa : 2 ≤ H.pa 1 ∧ H.pa 1 < count l := by unfold Heap.pa; omega
  cases phase with
  | seek =>
    apply root_position_of_same_frame
    rw [succ_seek]
    unfold seekNext
    split <;> rfl
  | tip =>
    have tip := TipAt.of_case r.1.1 r.1.2.1 r.1.2.2
    have away : 1 ≠ H.active := by have := tip.tip; omega
    exact root_position_of_same_frame (by simp [succ,Heap.tipped,Function.update_apply,away])
  | row =>
    rw [succ_row]
    by_cases two : 2 ≤ H.active
    · rw [if_pos two]
      exact root_position_of_same_frame (rowNext_keeps_root two).symm
    · rw [if_neg two]
      have one : H.active = 1 := by have := r.1.1.active.1; omega
      exact .inl (rootNext_position one r.2.2.root.2 (r.1.1.real.room _ pa.1 pa.2))
  | matched li ri =>
    have away : 1 ≠ H.active := by have := r.1.deep; omega
    apply root_position_of_same_frame
    rw [succ_matched]
    unfold matchedNext
    split_ifs <;> simp [Heap.matched,Heap.appended,Function.update_apply,away]
  | resume n =>
    rw [succ_resume]
    by_cases four : 4 ≤ H.active
    · rw [if_pos four]
      have two : 2 ≤ H.popped.active := by unfold Heap.popped; omega
      exact root_position_of_same_frame (rowNext_keeps_root two).symm
    · rw [if_neg four]
      have two := (r.2.2.resume n rfl).1
      have one : H.popped.active = 1 := by unfold Heap.popped; omega
      exact .inl (rootNext_position one r.2.2.root.2 (r.1.real.room _ pa.1 pa.2))
  | stopped => exact .inr rfl

/-- Root position is monotone throughout a finite realized seek. -/
theorem orbit_root_position {l : Layer} {I : Inputs} {h : Hash} {Offer : Heap → MachineState → Prop}
    {Inv : Heap → Ledger → Prop} {c : Config} {n : ℕ}
    (real : ∀ k < n, ∃ s, Real l I Offer Inv ((succ l I h)^[k] c) s) :
    RootPositionLE c.H ((succ l I h)^[n] c).H := by
  induction n with
  | zero => exact .inr rfl
  | succ n ih =>
    have before := ih (fun k hk => real k (Nat.lt_succ_of_lt hk))
    obtain ⟨s,seen⟩ := real n (Nat.lt_succ_self _)
    rw [Function.iterate_succ_apply']
    exact before.trans (succ_root_position seen)

private theorem rowNext_keeps_active {l : Layer} {H : Heap} {c : ℕ} {L : Ledger} :
    (rowNext l H c L).H.active = H.active := by
  unfold rowNext
  split <;> rfl

/-- The realized transition ending at a root hit strictly advances that root. -/
theorem root_stop_strict {l : Layer} {I : Inputs} {h : Hash} {Offer : Heap → MachineState → Prop}
    {Inv : Heap → Ledger → Prop} {c : Config} {s : MachineState} (r : Real l I Offer Inv c s)
    (early : c.phase ≠ .stopped) (stop : (succ l I h c).phase = .stopped)
    (atRoot : (succ l I h c).H.active = 1) : RootPositionLT c.H (succ l I h c).H := by
  obtain ⟨H,phase,L⟩ := c
  have bounds := count_four l
  have pa : 2 ≤ H.pa 1 ∧ H.pa 1 < count l := by unfold Heap.pa; omega
  cases phase with
  | seek =>
    cases found : seekCase l H <;> simp only [succ_seek,seekNext,found] at stop atRoot
    · exact (full_ne found atRoot).elim
    · cases stop
    · cases stop
    · cases stop
  | tip => cases stop
  | row =>
    rw [succ_row] at atRoot ⊢
    by_cases two : 2 ≤ H.active
    · rw [if_pos two,rowNext_keeps_active] at atRoot
      omega
    · rw [if_neg two]
      have one : H.active = 1 := by have := r.1.1.active.1; omega
      exact rootNext_position one r.2.2.root.2 (r.1.1.real.room _ pa.1 pa.2)
  | matched li ri =>
    have two := r.1.deep
    rw [succ_matched] at atRoot
    unfold matchedNext at atRoot
    split_ifs at atRoot <;> (change H.active = 1 at atRoot; omega)
  | resume n =>
    rw [succ_resume] at atRoot ⊢
    by_cases four : 4 ≤ H.active
    · rw [if_pos four,rowNext_keeps_active] at atRoot
      change H.active / 2 = 1 at atRoot
      omega
    · rw [if_neg four]
      have two := (r.2.2.resume n rfl).1
      have one : H.popped.active = 1 := by unfold Heap.popped; omega
      exact rootNext_position one r.2.2.root.2 (r.1.real.room _ pa.1 pa.2)
  | stopped => exact (early rfl).elim

/-- A complete native seek ending at an offer strictly advances its starting root. -/
theorem SeekStop.root_progress {l : Layer} {I : Inputs} {h : Hash} {H : Heap} {L : Ledger}
    {s : MachineState} {n : ℕ} (start : AtSeek l I H s) (shape : Shape l H none)
    (stop : SeekStop l I h (fun _ _ => True) ⟨H,.seek,L⟩ n)
    (offer : ((succ l I h)^[n] ⟨H,.seek,L⟩).H.active = 1) :
    RootPositionLT H ((succ l I h)^[n] ⟨H,.seek,L⟩).H := by
  cases n with
  | zero => have done := stop.done; cases done
  | succ n =>
    let c : Config := ⟨H,.seek,L⟩
    let P := detPhases (I := I) (h := h) (Offer := RootHit l I) (books_true l) (fun _ _ x => x)
    have init : P.Real c s := ⟨⟨start,trivial,shape⟩,fun no => by cases no⟩
    have seen (j : ℕ) (hj : j ≤ n+1) : ∃ v, P.Real ((succ l I h)^[j] c) v :=
      (P.reach (fun _ => True) (fun _ _ _ _ _ => trivial) init trivial stop.early j hj).2
    have before : RootPositionLE H ((succ l I h)^[n] c).H := by
      apply orbit_root_position (c := c) (n := n) (Offer := RootHit l I) (Inv := fun _ _ => True)
      intro k hk
      obtain ⟨v,reached⟩ := seen k (by omega)
      exact ⟨v,reached.1⟩
    obtain ⟨v,last⟩ := seen n (by omega)
    have atEnd := stop.done
    rw [Function.iterate_succ_apply'] at atEnd offer ⊢
    exact before.trans_lt (root_stop_strict last.1 (stop.early n (by omega)) atEnd offer)

end Traverse

/-- The ordered root pair determines both components of its search position. -/
def rootPairPosition (l : Layer) (li ri : ℕ) : ℕ × ℕ :=
  if ri < li then (2*li,linkValue (recAddr l 3 ri))
  else (2*ri+1,linkValue (recAddr l 2 li))

theorem RootHit.occupied_ordered_ranks {l : Layer} {I : Inputs} {H : Heap} {t : MachineState}
    (hit : RootHit l I H t) :
    ∃ li ri, li < (H.frame 2).recs.length ∧ ri < (H.frame 3).recs.length ∧
      t.getReg .x17 = recAddr l 2 li ∧ t.getReg .x18 = recAddr l 3 ri ∧
      rootPosition H = rootPairPosition l li ri := by
  obtain ⟨y,mem,link,left,right⟩ := hit.partner
  obtain ⟨k,hk,rfl⟩ := tagged_mem mem
  let step := (H.frame 1).step
  have countBound := count_four l
  have endRank := hit.shape.partner 1 le_rfl (by omega)
  have partner : k < step/2 + step%2 := by
    change k < (H.frame 1).step / 2 + (H.frame 1).step % 2
    rw [← endRank]
    exact hk
  have pa : 2 ≤ H.pa 1 ∧ H.pa 1 < count l := by unfold Heap.pa; omega
  have cap := hk.trans_le (hit.real.room _ pa.1 pa.2)
  have made : H.made none 1 := .inl (by rw [link]; exact rec_cur_ne pa.2 cap)
  have drawnLen := hit.shape.drawn 1 le_rfl (by omega)
  rw [if_pos made] at drawnLen
  have occupied : step/2 < (H.frame (H.dr 1)).recs.length := by
    change (H.frame 1).step/2 < _
    omega
  change t.getReg .x17 = (if step%2 = 1 then recAddr l (H.pa 1) k else recAddr l (H.dr 1) (step/2)) at left
  change t.getReg .x18 = (if step%2 = 1 then recAddr l (H.dr 1) (step/2) else recAddr l (H.pa 1) k) at right
  by_cases odd : step%2 = 1
  · have drawn : H.dr 1 = 3 := by change 2*1 + step%2 = 3; omega
    have other : H.pa 1 = 2 := by change 2*1 + (1-step%2) = 2; omega
    refine ⟨k,step/2,by simpa only [other] using hk,by simpa only [drawn] using occupied,
      by simpa only [odd,if_true,other] using left,
      by simpa only [odd,if_true,drawn] using right,?_⟩
    unfold rootPairPosition rootPosition
    rw [if_neg (show ¬ step/2 < k by omega),link,other]
    exact Prod.ext (show step = 2*(step/2)+1 by omega) rfl
  · have modZero : step%2 = 0 := by omega
    have drawn : H.dr 1 = 2 := by change 2*1 + step%2 = 2; omega
    have other : H.pa 1 = 3 := by change 2*1 + (1-step%2) = 3; omega
    refine ⟨step/2,k,by simpa only [drawn] using occupied,by simpa only [other] using hk,
      by simpa only [if_neg odd,drawn] using left,
      by simpa only [if_neg odd,other] using right,?_⟩
    unfold rootPairPosition rootPosition
    rw [if_pos (show k < step/2 by omega),link,other]
    exact Prod.ext (show step = 2*(step/2) by omega) rfl

theorem RootHit.ordered_ranks {l : Layer} {I : Inputs} {H : Heap} {t : MachineState}
    (hit : RootHit l I H t) :
    ∃ li ri, t.getReg .x17 = recAddr l 2 li ∧ t.getReg .x18 = recAddr l 3 ri ∧
      rootPosition H = rootPairPosition l li ri := by
  obtain ⟨li,ri,_,_,left,right,position⟩ := hit.occupied_ordered_ranks
  exact ⟨li,ri,left,right,position⟩

/-- Strict progress separates any two offers with known rank positions. -/
theorem root_offer_ranks_ne {l : Layer} {a b : Heap} {li ri li' ri' : ℕ}
    (progress : RootPositionLT a b) (first : rootPosition a = rootPairPosition l li ri)
    (second : rootPosition b = rootPairPosition l li' ri') : (li,ri) ≠ (li',ri') := by
  intro same
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  exact progress.ne (first.trans second.symm)

#print axioms Traverse.rootNext_position
#print axioms Traverse.succ_root_position
#print axioms Traverse.orbit_root_position
#print axioms Traverse.root_stop_strict
#print axioms Traverse.SeekStop.root_progress
#print axioms RootHit.occupied_ordered_ranks
#print axioms RootHit.ordered_ranks
#print axioms root_offer_ranks_ne

end
end Alias29.U2752.LogHeap.Logical
