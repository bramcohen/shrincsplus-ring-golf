import SignLogUpperCover2752

/-! Transfer upper-tree shortage and repeat counts to the root. -/
namespace Uniform2752.GiveUp.LogRows.Orders.UpperModel
open Alias29.Shortage (Ans)
open Uniform2752.JoinTails (Fixed Site widths moduli)
open Uniform2752.CountScreen (data)
open Uniform2752.CapRowBounds (rowMod label120)
open ShrincsGolfCandidate.Match (cntS)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {Q V : Type} {i : Fin 4}

theorem tracked_join [DecidableEq V] (k : Fin 3) (d : Fin 8)
    (agree : V → V → Bool) (cap : ℕ) (hc : (widths k).get d.castSucc ≤ cap)
    (l r : TreeModel Q V)
    (hl : (widths k).get d.succ ≤ l.oldCap) (hr : (widths k).get d.succ ≤ r.oldCap)
    (ha : ∀ a b : Ans, agree (l.outDec a) (r.outDec b) =
      decide ((lowBits 120 a).val % (moduli k).get d = (lowBits 120 b).val % (moduli k).get d))
    (sep : Disjoint l.region r.region) (pkt : V × V ↪ Q)
    (away : Disjoint (l.region ∪ r.region) (Set.range pkt)) (dec : Ans → V)
    (low : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b)
    (L : Tracked k (d.val + 1) l) (R : Tracked k (d.val + 1) r) :
    Tracked k d.val (TreeModel.joinNode agree ((widths k).get d.castSucc) cap hc
      l r sep pkt away dec low) := by
  intro T e
  let p := (embAddLeft (l.T + r.T) cap).trans e
  refine Cover.node (TreeModel.joinNodeFixedSite k d l r cap hl hr e)
    (L ((embAddLeft l.T r.T).trans p)) (R ((embAddRight l.T r.T).trans p)) ?_
  intro ω h
  rcases h with ⟨xs, ys, hx, hy, hlt⟩|rest
  · exact Or.inl (TreeModel.joinNode_fixed_short k d agree cap hc l r hl hr ha e ω xs ys hx hy hlt)
  · exact Or.inr rest

theorem constants (k : Fin 3) (hi : i.val = k.val + 1) :
    oldWidth i.val = (widths k).get (0 : Fin 8).succ ∧
    rowMod i.val = (moduli k).get 0 ∧
    (data i.val).offers = (widths k).get (0 : Fin 8).castSucc := by
  rw [hi]
  clear hi
  revert k
  decide +kernel

theorem root_upper (k : Fin 3) (hi : i.val = k.val + 1)
    (M : RootModel Q V i) (L : Tracked k 1 M.left) (R : Tracked k 1 M.right) :
    Upper k M.rootOldShortSlot := by
  obtain ⟨hw, hm, ho⟩ := constants k hi
  let top : Fixed k 0 M.T :=
    ⟨Finset.univ.map M.oldLeftSlots, Finset.univ.map M.oldRightSlots,
      M.oldSlots_disjoint, by simpa using hw, by simpa using hw⟩
  apply Cover.upper
  refine Cover.node top (L M.eL) (R M.eR) ?_
  intro ω h
  rcases h with ⟨xs, ys, hL, hR, hlt⟩|rest
  · left
    have hxs : oldWidth i.val ≤ xs.length :=
      M.left_old ▸ (M.left.slot_spec _ xs hL).2.1
    have hys : oldWidth i.val ≤ ys.length :=
      M.right_old ▸ (M.right.slot_spec _ ys hR).2.1
    let proj := fun a : Ans => (lowBits 120 a).val % (moduli k).get 0
    have ha : ∀ a b : Ans, rootAgree i (M.toLabel (M.left.outDec a))
        (M.toLabel (M.right.outDec b)) = decide (proj a = proj b) := by
      intro a b
      unfold rootAgree
      rw [M.label_mod_left a, M.label_mod_right b, hm]
      rfl
    have eq := disc_length_eq_cntS (rootAgree i) proj
      (fun a => M.toLabel (M.left.outDec a)) (fun b => M.toLabel (M.right.outDec b))
      ha M.oldLeftSlots M.oldRightSlots ω (xs.map M.toLabel) (ys.map M.toLabel)
      (by simpa using hxs) (by simpa using hys)
      (fun j hj => by
        rw [List.getElem_map, M.left.slot_entry _ xs j (lt_of_lt_of_le hj hxs) hL]; rfl)
      (fun j hj => by
        rw [List.getElem_map, M.right.slot_entry _ ys j (lt_of_lt_of_le hj hys) hR]; rfl)
    rw [eq, ho] at hlt
    simpa only [Fixed.short, top, cntS, proj] using hlt
  · exact Or.inr rest

theorem side_pairs (M : TreeModel Q V) (h : M.T ≤ 65536) :
    M.repPairs.card ≤ 65536 * 65536 := by
  refine (Finset.card_le_univ _).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul h h

theorem repeat_bound (M : RootModel Q V i) (l : M.left.T ≤ 65536) (r : M.right.T ≤ 65536) :
    M.allRepPairs.card ≤ 2 ^ 33 := by
  refine (Finset.card_union_le _ _).trans ?_
  exact (Nat.add_le_add ((mapPairs_card_le M.eL _).trans (side_pairs M.left l))
    ((mapPairs_card_le M.eR _).trans (side_pairs M.right r))).trans (by decide +kernel)

#print axioms tracked_join
#print axioms constants
#print axioms root_upper
#print axioms side_pairs
#print axioms repeat_bound
end Uniform2752.GiveUp.LogRows.Orders.UpperModel
