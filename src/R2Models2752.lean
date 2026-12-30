import R2Payload2752

/-! See R2Models2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Uniform2752.CapRowBounds (rowMod rowChildCap label120 deltaCap deltaFormula)
open Uniform2752.GiveUp.LogRows.Orders (Causal FreshAt coupleEquiv coupleEquiv_fresh)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open Uniform2752.GiveUp.LogRows.Orders (RootModel Upper Owner lowBits slotBucketOvf
  slot_bucket_le slot_repeatsCap RepeatsCap)
open ShrincsGolfCandidate.Match (pr pr_or pr_mono)
open Uniform2752.JoinTails (Fixed exponent any_short_le)
open Uniform2753.CountScreen.Rates (loss)
open Uniform2754.Shortage (profile)
variable {J V : Type} [Fintype J] [DecidableEq J] {sp : DrawSplit J} {i : Fin 4}
open Uniform2752.GiveUp.LogRows.Orders (oldWidth rootAgree slot_join disc_length_eq_cntS)

theorem reader_pair_count {Q : Type} (M : RootModel Q V i) (slots : M.T ≤ 2^20) :
    #M.allRepPairs ≤ 2^40 := by
  refine (Finset.card_le_univ _).trans ?_
  rw [Fintype.card_prod,Fintype.card_fin]
  exact (Nat.mul_le_mul slots slots).trans (by decide +kernel)

/-- The old join part of RootModel.capEvents_owner, independent of the extra joins. -/
theorem reader_owner_join {Q : Type} (M : RootModel Q V 0)
    {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64)
    (oL_old : Owner 9667 ((profile u).tail) (fun ω => M.left.oldShort (ω ∘ M.eL)))
    (oR_old : Owner 9667 ((profile u).tail) (fun ω => M.right.oldShort (ω ∘ M.eR))) :
    Owner 722181 (profile u) M.rootOldShortSlot := by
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

theorem reader_owner_sides (sp : DrawSplit J) (M : RootModel sp.N V 0)
    (slots : M.T ≤ 2^20) {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64)
    (left : Owner 9667 ((profile u).tail) (fun ω => M.left.oldShort (ω ∘ M.eL)))
    (right : Owner 9667 ((profile u).tail) (fun ω => M.right.oldShort (ω ∘ M.eR))) :
    pr (fun v => flagged M (sp.equiv v).1) ≤ (loss 0 : ℝ) :=
  reader_owner sp M (reader_pair_count M slots) hu (reader_owner_join M hu left right)

#print axioms reader_pair_count
#print axioms reader_owner_join
#print axioms reader_owner_sides
end Uniform2752.Reuse.Mask.LogRows
end
