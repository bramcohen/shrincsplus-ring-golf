import SignLogCapNondraw2752
import Uniform2752MaskFirstFacts

/-! R3oOwner2752 §§4–5. Keep the old prefix with the physical bucket event. -/
namespace Uniform2752.GiveUp.LogRows.Orders
open ShrincsGolf
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
open Uniform2754.Shortage (profile loss bill bill16 bill32 bill64)
open Uniform2752.CountScreen (data newCT)
open Uniform2752.CapRowBounds (deltaCap rowMod label120)
open Uniform2752.Reuse.Mask (OwnerRow DrawSplit OwnerFacts)
open DirectRows (strictHit matchOffer listSeries refusal)
open ShrincsGolfCandidate.Match (pr pr_or pr_equiv pr_fst)
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

namespace RootModel
variable {Q V : Type} [Fintype Q] [DecidableEq Q]

theorem owner_short (M : RootModel Q V 0) {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64)
    (size : M.T ≤ 89220)
    (oL_old : Owner 9667 ((profile u).tail) (fun ω => M.left.oldShort (ω ∘ M.eL)))
    (oR_old : Owner 9667 ((profile u).tail) (fun ω => M.right.oldShort (ω ∘ M.eR))) :
    pr (fun z => ¬ (M.rootOf z).Good 0 ∨ ((M.rootOf z).Good 0 ∧ M.ovfOf z)) ≤
      (Uniform2753.CountScreen.Rates.loss 0 : ℝ) := by
  have hprof_eq : profile u = (7, 9667) :: (profile u).tail := by
    rcases hu with rfl | rfl | rfl <;> rfl
  have hagree7 : ∀ a b : Ans,
      rootAgree 0 (M.toLabel (M.left.outDec a)) (M.toLabel (M.right.outDec b)) =
        decide (lowBits 7 a = lowBits 7 b) := by
    intro a b
    unfold rootAgree
    rw [M.label_mod_left a, M.label_mod_right b]
    change decide (label120 (rowMod 0) a = label120 (rowMod 0) b) = _
    have h7 : ∀ x : Ans, label120 (rowMod 0) x = (lowBits 7 x).val := by
      intro x
      unfold label120 rowMod lowBits
      dsimp only
      exact Nat.mod_mod_of_dvd x.toNat (by decide : 128 ∣ 2 ^ 120)
    rw [h7 a, h7 b]
    simp [Fin.ext_iff]
  have hold_owner : Owner 722181 (profile u) M.rootOldShortSlot := by
    rw [hprof_eq]
    refine Owner.node (fun _ h => h) ?_ oL_old oR_old
    refine slot_join (by decide : 7 ≤ 256) (univ.map M.oldLeftSlots) (univ.map M.oldRightSlots)
      M.oldSlots_disjoint (by rw [card_map, card_fin]; decide)
      (by rw [card_map, card_fin]; decide) ?_
    rintro ω ⟨xs, ys, hL, hR, hlt⟩
    have hxs_len : oldWidth (0 : Fin 4).val ≤ xs.length :=
      M.left_old ▸ (M.left.slot_spec _ xs hL).2.1
    have hys_len : oldWidth (0 : Fin 4).val ≤ ys.length :=
      M.right_old ▸ (M.right.slot_spec _ ys hR).2.1
    have hcnt := disc_length_eq_cntS (rootAgree 0) (lowBits 7)
      (fun a => M.toLabel (M.left.outDec a)) (fun b => M.toLabel (M.right.outDec b))
      hagree7 M.oldLeftSlots M.oldRightSlots ω (xs.map M.toLabel) (ys.map M.toLabel)
      (by simpa using hxs_len) (by simpa using hys_len)
      (fun k hk => by
        rw [List.getElem_map, M.left.slot_entry _ xs k (lt_of_lt_of_le hk hxs_len) hL]; rfl)
      (fun k hk => by
        rw [List.getElem_map, M.right.slot_entry _ ys k (lt_of_lt_of_le hk hys_len) hR]; rfl)
    rw [← hcnt]
    exact hlt
  have card : #M.allRepPairs ≤ 2 ^ 33 := by
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul size size).trans (by decide)
  let repeats := fun ω : Fin M.T → Ans =>
    ∃ p ∈ M.allRepPairs, lowBits 119 (ω p.2) = lowBits 119 (ω p.1)
  have rep : RepeatsCap 33 repeats :=
    slot_repeatsCap M.allRepPairs card M.allRepPairs_sep (fun _ h => h)
  have price : bill u ≤ 39 / 2 ^ 36 := by
    rcases hu with rfl | rfl | rfl
    · exact bill16
    · exact bill32.trans (by norm_num)
    · exact bill64.trans (by norm_num)
  have low : loss 722181 (profile u) ≤ bill u := by
    unfold bill
    exact le_add_of_nonneg_right (by positivity)
  have old : pr (fun z => ¬ (M.rootOf z).Good 0) ≤
      (39 : ℝ) / 2 ^ 36 + 1 / 2 ^ (119 - 33 : ℕ) :=
    (pr_coupled_le M.causal M.old_transfer).trans
      ((pr_or M.rootOldShortSlot repeats).trans
        (add_le_add (hold_owner.bound.trans (low.trans price)) (rep.bound (by decide))))
  have bucket : pr (fun z => (M.rootOf z).Good 0 ∧ M.ovfOf z) ≤ (deltaCap 0 : ℝ) :=
    (pr_coupled_le M.causal M.ovf_transfer).trans (slot_bucket_le 0 M.childSlots)
  refine (pr_or _ _).trans ((add_le_add old bucket).trans ?_)
  norm_num [deltaCap, Uniform2753.CountScreen.Rates.loss]

#print axioms owner_short
end RootModel

def ownerOfOrders {D : Finset Query} {L : Uniform2752.Reuse.Mask.Layout D}
    (U : OwnerRow L) (p : Digest.Place) (x : D → Ans) (sp : DrawSplit (L.leaf.J p))
    (c : Fin (newCT 0)) (root : (sp.N → Ans) → Root)
    (ovf : (sp.N → Ans) → Prop)
    (small : pr (fun z => ¬ (root z).Good 0 ∨ ((root z).Good 0 ∧ ovf z)) ≤
      (Uniform2753.CountScreen.Rates.loss 0 : ℝ))
    (run : ∀ v : L.leaf.J p → Ans, let z := (sp.equiv v).1
      (root z).Good 0 → ¬ ovf z →
      lost (strictHit c) (matchOffer c) (fun j => BitVec.ofFin ((sp.equiv v).2 j))
        ((root z).order 0) 14 = false →
      U.exitOne (U.t p x) (U.nb p ((L.leaf.place p).install x v))) :
    OwnerFacts U p x where
  sp := sp
  short z := ¬ (root z).Good 0 ∨ ((root z).Good 0 ∧ ovf z)
  pairs z ok := listSeries _ ((root z).size 0 (by by_contra h; exact ok (.inl h)))
    (((root z).unique 0 (by by_contra h; exact ok (.inl h))).sublist (List.take_sublist _ _))
  carry := c
  loss := ((pr_equiv sp.equiv (fun z =>
      ¬ (root z.1).Good 0 ∨ ((root z.1).Good 0 ∧ ovf z.1))).trans
    (pr_fst (Ω' := CarryPath.Table (2^256))
      (fun z => ¬ (root z).Good 0 ∨ ((root z).Good 0 ∧ ovf z)))).le.trans small
  issue v ok win := by
    have good : (root (sp.equiv v).1).Good 0 := by
      by_contra h
      exact ok (.inl h)
    apply run v good (fun bad => ok (.inr ⟨good,bad⟩))
    apply Bool.eq_false_iff.mpr
    intro fail
    have eq := refusal c (fun j => BitVec.ofFin ((sp.equiv v).2 j)) _
      ((root _).size 0 good) (((root _).unique 0 good).sublist (List.take_sublist _ _)) 14
    have no := eq.trans (failed_take _ _ _ _ _ _ fail)
    exact Bool.false_ne_true (win.symm.trans no)

#print axioms ownerOfOrders
end
end Uniform2752.GiveUp.LogRows.Orders
