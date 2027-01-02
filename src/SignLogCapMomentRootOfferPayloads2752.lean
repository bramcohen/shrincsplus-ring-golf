import SignLogUpperInsert2752
import SignLogCapMomentRootOfferProgress2752
import SignLogLowerReturnLoop2752

/-! Payload uniqueness and retention at the children of a lower-tree offer root.
See docs/reduction/SharedRootOfferPayloads2752.md. -/

namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (parent)
open Signer.Scan.Stores.UpperOffer (query words)
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open Uniform2752.GiveUp.LogRows.Orders (Label)
open Upper (Shows slot valOf value value_eq color shade pair_tag)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

def childValues (H : Heap) (j : ℕ) : List Label := (H.frame j).recs.map valOf

def ChildValuesExtend (H G : Heap) : Prop :=
  ∀ j, j = 2 ∨ j = 3 → ∃ tail, childValues G j = childValues H j ++ tail

theorem ChildValuesExtend.trans {H G K : Heap} (first : ChildValuesExtend H G) (next : ChildValuesExtend G K) :
    ChildValuesExtend H K := by
  intro j child
  obtain ⟨a,eqA⟩ := first j child
  obtain ⟨b,eqB⟩ := next j child
  exact ⟨a ++ b,by rw [eqB,eqA,List.append_assoc]⟩

structure RootChildValues (l : Layer) (H : Heap) : Prop where
  tags : ∀ j, j = 2 ∨ j = 3 → Shows (LogHeap.modulus l 1) (H.frame j).recs (childValues H j)
  unique : ∀ j, j = 2 ∨ j = 3 → (childValues H j).Nodup

private theorem fixed_root_child_values {l : Layer} {H G : Heap} (old : RootChildValues l H)
    (same : ∀ j, j = 2 ∨ j = 3 → (G.frame j).recs = (H.frame j).recs) :
    ChildValuesExtend H G ∧ RootChildValues l G := by
  have values (j : ℕ) (child : j = 2 ∨ j = 3) : childValues G j = childValues H j := by
    unfold childValues
    rw [same j child]
  refine ⟨fun j child => ⟨[],by rw [values j child,List.append_nil]⟩,⟨?_,?_⟩⟩
  · intro j child
    rw [same j child,values j child]
    exact old.tags j child
  · intro j child
    rw [values j child]
    exact old.unique j child

private theorem appended_root_child_values {l : Layer} {H : Heap} {v : BitVec 256} {li ri : ℕ}
    (child : H.active = 2 ∨ H.active = 3) (old : RootChildValues l H) (fresh : Fresh l H v) :
    ChildValuesExtend H (H.appended l li ri v) ∧ RootChildValues l (H.appended l li ri v) := by
  have half : H.active / 2 = 1 := child.elim (fun e => by rw [e]; decide) (fun e => by rw [e]; decide)
  let m := LogHeap.modulus l 1
  let oldValues := childValues H H.active
  let newRec := pairRec l H li ri v (LogHeap.modulus l (H.active / 2)) 0
  have shown : Shows m H.top.recs oldValues := old.tags _ child
  have charge : newRec.tag = color m (valOf newRec) := by
    unfold newRec m
    rw [half]
    exact pair_tag _ _ _ _ _ _ _
  have freshValue : valOf newRec ∉ oldValues := by
    intro mem
    rw [← shown.values] at mem
    obtain ⟨r,member,eq⟩ := List.mem_map.mp mem
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp member
    have slotEq : slot H.top.recs k.val = H.top.recs.get k := Upper.slot_eq k.isLt
    have equal : valOf (slot H.top.recs k.val) = valOf newRec := by rw [slotEq]; exact eq
    have tag := shown.tags k.val k.isLt
    rw [equal,← charge] at tag
    have test : (slot H.top.recs k.val).tag = BitVec.ofNat 32 (H.label l v) := tag
    have limbs := (value_eq (slot H.top.recs k.val) newRec).mp (congrArg Fin.val equal)
    exact (fresh.2 _ k.isLt test).elim (fun no => no limbs.1) (fun no => no limbs.2)
  have before : Shows m (oldRecs l H v) oldValues := by
    unfold oldRecs
    split
    · exact shown
    · exact shown.link _ _
  have new : Shows m (appendedFrame l H li ri v).recs (oldValues ++ [valOf newRec]) := by
    rw [appended_recs]
    exact before.snoc newRec charge
  have finished : childValues (H.appended l li ri v) H.active = oldValues ++ [valOf newRec] := by
    unfold childValues
    rw [Heap.appended,Function.update_self]
    exact new.values
  have kept (j : ℕ) (neq : j ≠ H.active) :
      ((H.appended l li ri v).frame j).recs = (H.frame j).recs := by simp [Heap.appended,neq]
  have keptValues (j : ℕ) (neq : j ≠ H.active) :
      childValues (H.appended l li ri v) j = childValues H j := by unfold childValues; rw [kept j neq]
  constructor
  · intro j _
    by_cases same : j = H.active
    · subst j; exact ⟨_,finished⟩
    · exact ⟨[],by rw [keptValues j same,List.append_nil]⟩
  · constructor
    · intro j isChild
      by_cases same : j = H.active
      · subst j
        rw [finished,Heap.appended,Function.update_self]
        exact new
      · rw [kept j same,keptValues j same]
        exact old.tags j isChild
    · intro j isChild
      by_cases same : j = H.active
      · subst j
        rw [finished]
        refine List.nodup_append.mpr ⟨old.unique _ child,List.nodup_singleton _,?_⟩
        intro a inA b inB eq
        rw [List.mem_singleton.mp inB] at eq
        exact freshValue (eq ▸ inA)
      · rw [keptValues j same]
        exact old.unique j isChild

private theorem rowNext_keeps_records {l : Layer} {H : Heap} {c : ℕ} {L : Ledger} (j : ℕ) :
    ((rowNext l H c L).H.frame j).recs = (H.frame j).recs := by
  unfold rowNext
  split <;> exact restate_recs _ _ _ _

private theorem rootNext_keeps_records {l : Layer} {H : Heap} {L : Ledger} (j : ℕ) :
    ((rootNext l H L).H.frame j).recs = (H.frame j).recs := by
  unfold rootNext
  split <;> exact restate_recs _ _ _ _

/-- All actual search steps preserve previously occupied root-child ranks and their uniqueness. -/
theorem succ_root_child_values {l : Layer} {I : Inputs} {h : Hash} {Offer : Heap → MachineState → Prop}
    {Inv : Heap → Ledger → Prop} {c : Config} {s : MachineState}
    (r : Real l I Offer Inv c s) (data : RootChildValues l c.H) :
    ChildValuesExtend c.H (succ l I h c).H ∧ RootChildValues l (succ l I h c).H := by
  obtain ⟨H,phase,L⟩ := c
  have bound := count_four l
  cases phase with
  | seek =>
    apply fixed_root_child_values data
    intro j _
    rw [succ_seek]
    unfold seekNext
    split <;> rfl
  | tip =>
    have tip := TipAt.of_case r.1.1 r.1.2.1 r.1.2.2
    apply fixed_root_child_values data
    intro j child
    have away : j ≠ H.active := by have := tip.tip; omega
    simp [succ,Heap.tipped,Function.update_apply,away]
  | row =>
    apply fixed_root_child_values data
    intro j _
    rw [succ_row]
    split
    · exact rowNext_keeps_records j
    · exact rootNext_keeps_records j
  | matched li ri =>
    have two := r.1.deep
    rw [succ_matched]
    unfold matchedNext
    split
    next four =>
      apply fixed_root_child_values data
      intro j child
      have away : j ≠ H.active := by omega
      simp [Heap.matched,Function.update_apply,away]
    next small =>
      split
      next fresh => exact appended_root_child_values (by omega) data fresh
      next => exact fixed_root_child_values data (fun _ _ => rfl)
  | resume n =>
    apply fixed_root_child_values data
    intro j _
    rw [succ_resume]
    split
    · exact rowNext_keeps_records j
    · exact rootNext_keeps_records j
  | stopped => exact fixed_root_child_values data (fun _ _ => rfl)

theorem Produced.root_child_values {l : Layer} {I : Inputs} {H : Heap} (made : Produced l I H) :
    RootChildValues l H := by
  induction made with
  | empty => exact ⟨fun j _ => ⟨rfl,by intro i bound; cases bound⟩,fun _ _ => List.nodup_nil⟩
  | step h prior live _ haveIt => exact (succ_root_child_values live.1 haveIt).2

/-- The native seek retains the values at every earlier occupied root-child slot. -/
theorem SeekStop.root_child_data {l : Layer} {I : Inputs} {h : Hash} {H : Heap} {L : Ledger}
    {s : MachineState} {n : ℕ} (start : AtSeek l I H s) (shape : Shape l H none)
    (old : RootChildValues l H) (stop : SeekStop l I h (fun _ _ => True) ⟨H,.seek,L⟩ n) :
    ChildValuesExtend H ((succ l I h)^[n] ⟨H,.seek,L⟩).H ∧
      RootChildValues l ((succ l I h)^[n] ⟨H,.seek,L⟩).H := by
  let c : Config := ⟨H,.seek,L⟩
  let P := detPhases (I := I) (h := h) (Offer := RootHit l I) (books_true l) (fun _ _ x => x)
  have init : P.Real c s := ⟨⟨start,trivial,shape⟩,fun no => by cases no⟩
  have holds := P.reach (fun b => ChildValuesExtend H b.H ∧ RootChildValues l b.H)
    (fun b _ real _ keep => by
      obtain ⟨step,next⟩ := succ_root_child_values real.1 keep.2
      exact ⟨keep.1.trans step,next⟩)
    init ⟨fun _ _ => ⟨[],by simp⟩,old⟩ stop.early n le_rfl
  exact holds.1

theorem SeekStop.root_child_extension {l : Layer} {I : Inputs} {h : Hash} {H : Heap} {L : Ledger}
    {s : MachineState} {n : ℕ} (start : AtSeek l I H s) (shape : Shape l H none)
    (old : RootChildValues l H) (stop : SeekStop l I h (fun _ _ => True) ⟨H,.seek,L⟩ n) :
    ChildValuesExtend H ((succ l I h)^[n] ⟨H,.seek,L⟩).H :=
  (stop.root_child_data start shape old).1

private theorem equal_retained_values_same_rank {l : Layer} {H G : Heap} {j i k : ℕ}
    (extension : ChildValuesExtend H G) (unique : RootChildValues l G)
    (child : j = 2 ∨ j = 3) (older : i < (H.frame j).recs.length) (recent : k < (G.frame j).recs.length)
    (same : valOf (slot (H.frame j).recs i) = valOf (slot (G.frame j).recs k)) : i = k := by
  obtain ⟨tail,listEq⟩ := extension j child
  have oldBound : i < (childValues H j).length := by simpa only [childValues,List.length_map] using older
  have inAppend : i < (childValues H j ++ tail).length := by rw [List.length_append]; omega
  have newBound : i < (childValues G j).length := by rw [listEq]; exact inAppend
  have lastBound : k < (childValues G j).length := by simpa only [childValues,List.length_map] using recent
  have keep : (childValues G j)[i] = (childValues H j)[i] :=
    (List.getElem_of_eq listEq _).trans (List.getElem_append_left oldBound)
  apply (List.Nodup.getElem_inj_iff (unique.unique j child)).mp
  change (childValues G j)[i] = (childValues G j)[k]
  rw [keep,childValues,childValues,List.getElem_map,List.getElem_map,← Upper.slot_eq older,← Upper.slot_eq recent]
  exact same

/-- Equal physical offers at ordered root positions would repeat the same rank pair. -/
theorem root_offer_query_ne {l : Layer} {I : Inputs} {H G : Heap} {s t : MachineState}
    (earlier : RootHit l I H s) (later : RootHit l I G t)
    (progress : RootPositionLT H G) (extension : ChildValuesExtend H G)
    (unique : RootChildValues l G) : query (parent l) s ≠ query (parent l) t := by
  intro equal
  obtain ⟨li,ri,liBound,riBound,left,right,firstPos⟩ := earlier.occupied_ordered_ranks
  obtain ⟨li',ri',liBound',riBound',left',right',nextPos⟩ := later.occupied_ordered_ranks
  have four := count_four l
  have leftRec := earlier.real.recs 2 (by decide) (by omega) li liBound
  have rightRec := earlier.real.recs 3 (by decide) (by omega) ri riBound
  have leftRec' := later.real.recs 2 (by decide) (by omega) li' liBound'
  have rightRec' := later.real.recs 3 (by decide) (by omega) ri' riBound'
  have word (k : ℕ) (small : k < 8) : words (parent l) s k = words (parent l) t k := by
    have e := congrArg (fun q : Query => unpackWord q.2 k) equal
    unfold query at e
    rw [query_word 1 (by decide) _ (by simpa using small),
      query_word 1 (by decide) _ (by simpa using small)] at e
    exact e
  have lowL := word 2 (by decide)
  have highL := word 3 (by decide)
  have lowR := word 4 (by decide)
  have highR := word 5 (by decide)
  simp only [words,left,left'] at lowL highL
  simp only [words,right,right'] at lowR highR
  rw [leftRec.lo,leftRec'.lo] at lowL
  rw [leftRec.hi,leftRec'.hi] at highL
  rw [rightRec.lo,rightRec'.lo] at lowR
  rw [rightRec.hi,rightRec'.hi] at highR
  have sameL : valOf (slot (H.frame 2).recs li) = valOf (slot (G.frame 2).recs li') := by
    apply Fin.ext
    rw [Upper.slot_eq liBound,Upper.slot_eq liBound']
    exact (value_eq _ _).mpr ⟨lowL,highL⟩
  have sameR : valOf (slot (H.frame 3).recs ri) = valOf (slot (G.frame 3).recs ri') := by
    apply Fin.ext
    rw [Upper.slot_eq riBound,Upper.slot_eq riBound']
    exact (value_eq _ _).mpr ⟨lowR,highR⟩
  have eqL := equal_retained_values_same_rank extension unique (.inl rfl) liBound liBound' sameL
  have eqR := equal_retained_values_same_rank extension unique (.inr rfl) riBound riBound' sameR
  exact root_offer_ranks_ne progress firstPos nextPos (Prod.ext eqL eqR)

private theorem NativeOfferRound.progress {l : Layer} {I : Inputs} {h : Hash} {H : Heap}
    (round : NativeOfferRound l I h H) (old : RootChildValues l H) :
    RootPositionLT H round.offer.heap ∧ ChildValuesExtend H round.offer.heap ∧
      RootChildValues l round.offer.heap :=
  ⟨round.stop.root_progress round.seek round.shape round.hit.act,
    round.stop.root_child_data round.seek round.shape old⟩

/-- Every retained hit advances and extends the starting heap and its predecessors. -/
theorem NativeOfferTape.ordered {l : Layer} {I : Inputs} {h : Hash} {H : Heap}
    {qs : List Query} {offers : List (NativeOffer l I)} (tape : NativeOfferTape l I h H qs offers)
    (old : RootChildValues l H) :
    (∀ o ∈ offers, RootPositionLT H o.heap ∧ ChildValuesExtend H o.heap ∧ RootChildValues l o.heap) ∧
      offers.Pairwise (fun a b => RootPositionLT a.heap b.heap ∧ ChildValuesExtend a.heap b.heap ∧
        RootChildValues l b.heap) := by
  revert old
  induction tape with
  | miss => intro _; exact ⟨by intro o mem; cases mem,.nil⟩
  | final round =>
    intro old
    refine ⟨?_,by simp⟩
    intro o mem
    have same := List.mem_singleton.mp mem
    subst o
    exact round.progress old
  | more round _ _ ih =>
    intro old
    obtain ⟨advance,retain,data⟩ := round.progress old
    obtain ⟨tail,ordered⟩ := ih data
    constructor
    · intro o mem
      rcases List.mem_cons.mp mem with rfl | found
      · exact ⟨advance,retain,data⟩
      · obtain ⟨later,extends,values⟩ := tail o found
        exact ⟨advance.trans later,retain.trans extends,values⟩
    · exact List.pairwise_cons.mpr ⟨tail,ordered⟩

/-- The exact real offer request list has no repeated physical packet. -/
theorem NativeOfferTape.packets_nodup {l : Layer} {I : Inputs} {h : Hash} {H : Heap}
    {qs : List Query} {offers : List (NativeOffer l I)} (tape : NativeOfferTape l I h H qs offers)
    (old : RootChildValues l H) : (offers.map NativeOffer.packet).Nodup := by
  apply List.pairwise_map.mpr
  refine (tape.ordered old).2.imp ?_
  intro a b ordered
  exact root_offer_query_ne a.hit b.hit ordered.1 ordered.2.1 ordered.2.2

#print axioms succ_root_child_values
#print axioms Produced.root_child_values
#print axioms SeekStop.root_child_data
#print axioms SeekStop.root_child_extension
#print axioms root_offer_query_ne
#print axioms NativeOfferTape.packets_nodup

end
end Alias29.U2752.LogHeap.Logical.Traverse
