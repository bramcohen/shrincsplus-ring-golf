import Uniform2754IncompleteRowsSound
import Uniform2754IncompleteFeesLink
import Uniform2754IncompleteSeedLink
import Alias29PinAllSubset
import Alias29PinAllFree

namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.IncompleteGuard
open Contacts PhysicalRanks Finset
open _root_.Uniform2754
open _root_.Uniform2754.IncompleteEndFold
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

variable {H : Type}

/-- The chosen guard set uses at most four real names. Every noncenter is
fresh in both end words. Even an outer mark at date 45 is excluded. -/
theorem contributors [DecidableEq H] (p : H → Path) (w : Path) (c : H → Column) (b : Column)
    (ok : Guard (fun a => realize ((p a).site 44) (c a)) (realize (w.site 44) b)) :
    ∃ S : Finset H, S.card ≤ 4 ∧
      Guard (fun a : S => realize ((p a).site 44) (c a)) (realize (w.site 44) b) ∧
      ∀ a ∈ S, ((p a).site 44 ≠ w.site 44 → Models8 (p a) w .dark) ∧
        ∀ i < 8, ¬outerAt (completePath (p a) (c a)) (completePath w b) 36 i := by
  obtain ⟨S,l,g,r⟩ := fourGuard ok
  exact ⟨S,l,g,fun a h => ⟨allQuiet (r a h),fun _ u m => allFree m u (r a h)⟩⟩

/-- Six possible sites per noncenter and one ordering divisor on fresh
names. At cut 44 a second divisor applies to the center names. -/
theorem joint [Fintype H] (e : H → Bool) (small : Fintype.card H ≤ 4) :
    (∏ j, if e j then (1:ℚ) else 6)*jointPrice e / (edges e).factorial =
      (IncompleteRows.fee (heads e) (edges e) : ℚ) := by
  rw [mergedJoint e small,merged,IncompleteRows.fee,
    _root_.Uniform2754.IncompleteFeesLink.fees_eq]
  push_cast
  field_simp

theorem chosenBill (S : Finset H) (m : ℕ) :
    (∑ d ∈ range (min S.card (4-m)+1),
      ∑ _ ∈ S.powersetCard d, IncompleteRows.fee d m) =
    billOf IncompleteRows.fee S.card m := by
  simp [billOf,card_powersetCard,nsmul_eq_mul]

theorem guardPrice (S : Finset H) (m r : ℕ) (p : ℚ≥0 × ℚ≥0) (small : m ≤ 4) :
    guardSeed (billOf IncompleteRows.fee) p ⟨S.card,m,r⟩ =
      ∑ d ∈ range (min S.card (4-m)+1),
        ∑ _ ∈ S.powersetCard d, IncompleteRows.fee d m * lin 1 p m m r := by
  simp only [guardSeed,if_pos small,←chosenBill,sum_mul]

theorem cutPrice (p : ℚ≥0 × ℚ≥0) (h r : ℕ) (small : h ≤ 4) :
    (cut44 (fun d m => IncompleteRows.fee d m / d.factorial) p h r : ℚ) =
    ∑ d ∈ range (h+1), (6:ℚ)^(h-d) * firstCond d (h-d) /
      (h-d).factorial / d.factorial * (lin 1 p h h r : ℚ) := by
  rw [cut44,if_pos small,sum_mul]
  push_cast
  refine sum_congr rfl fun d hd => ?_
  have bound := mem_range.mp hd
  rw [mergedEq (by omega : d+(h-d) ≤ 4),merged,IncompleteRows.fee,
    _root_.Uniform2754.IncompleteFeesLink.fees_eq]
  push_cast
  field_simp

/-- With physical center and fresh sets the extra truncation diagonal
cannot occur, so the existing seed link suffices. -/
theorem physicalSeed [DecidableEq H] [Fintype H] (S F : Finset H) (sep : Disjoint S F)
    (bound : Fintype.card H ≤ 28) :
    (_root_.Uniform2754.IncompleteSeedForm.virt S.card F.card : ℚ) =
       table8 S.card F.card / (F.card.factorial : ℚ) := by
  apply _root_.Uniform2754.IncompleteSeedLink.seed_terminal
  rw [←card_union_of_disjoint sep]
  exact (card_le_univ _).trans bound

/-- A selected physical set contributes a genuine term of the survivor
sum, including its first-position price for every fresh helper. -/
theorem selected [Fintype H] (e : H → Bool) (small : Fintype.card H ≤ 4)
    (live r : ℕ) (fit : heads e ≤ live) (p : ℚ≥0 × ℚ≥0) :
    ((∏ j, if e j then (1:ℚ) else 6)*jointPrice e / (edges e).factorial) *
      (lin 1 p (edges e) (edges e) r : ℚ) ≤
      (guardSeed (billOf IncompleteRows.fee) p ⟨live,edges e,r⟩ : ℚ) := by
  have count : heads e + edges e ≤ 4 := by
    rw [heads,edges,card_filter_add_card_filter_not,card_univ]
    exact small
  have m : heads e ∈ range (min live (4-edges e)+1) := mem_range.mpr (by omega)
  have one : (1 : ℚ≥0) ≤ live.choose (heads e) := by
    exact_mod_cast Nat.choose_pos fit
  have pay : IncompleteRows.fee (heads e) (edges e) ≤ billOf IncompleteRows.fee live (edges e) := by
    unfold billOf
    refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) m)
    exact le_mul_of_one_le_left zero_le one
  rw [joint e small,guardSeed]
  simp only [if_pos (by omega : edges e ≤ 4),NNRat.coe_mul]
  exact mul_le_mul_of_nonneg_right (NNRat.coe_le_coe.mpr pay) (by positivity)

#print axioms selected
#print axioms contributors
#print axioms joint
#print axioms guardPrice
#print axioms cutPrice
#print axioms physicalSeed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.IncompleteGuard
