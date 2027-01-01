import Uniform2752LargeFirstReadGroup
import Uniform2752LargeFirstReadClose

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (y : (z : Fin 11) → Naming q t c z)
    (fallback : Fin q) (v : Fin q → Donor.Tape45 (Event.width k))

variable (ok : p.Active k t r S c labels x y v)
include ok

local notation "name" => p.runLabel k t r S c labels x y fallback
local notation "visit" => p.runPoint k t r c x

theorem must_le (z : Fin 11) : must (compulsory c z) ≤ (t.arrivals z).val := by
  have fit := ok.fits z
  dsimp only at fit
  rw [← fit.2,(ok.counts z).2.2]
  cases e : labels z with
  | none => exact Nat.zero_le _
  | some l => exact card_pos.mpr ⟨l,fit.1 l e⟩

omit ok in
theorem runs_size (z : Fin 11) (le : must (compulsory c z) ≤ (t.arrivals z).val) :
    (univ.filter fun a : Runs t c => runBlock t c a = z).card ≤
      (t.state z.castSucc).1.val + (t.arrivals z).val := by
  let A := univ.image (fun i : Fin (t.state z.castSucc).1.val =>
    (Sum.inl ⟨z,i⟩ : Runs t c))
  let B := univ.image (fun i : Fin ((t.arrivals z).val - must (compulsory c z)) =>
    (Sum.inr (.inl ⟨z,i⟩) : Runs t c))
  let C := univ.image (fun i : Fin (must (compulsory c z)) =>
    (Sum.inr (.inr ⟨z,i⟩) : Runs t c))
  have sub : (univ.filter fun a : Runs t c => runBlock t c a = z) ⊆ A ∪ B ∪ C := by
    intro a ha
    have eq := (mem_filter.mp ha).2
    rcases a with ⟨w,i⟩|⟨w,i⟩|⟨w,i⟩ <;> change w = z at eq <;> subst w
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have sizes := (card_le_card sub).trans (card_union_le _ _)
  have sum := card_union_le A B
  have sa : A.card ≤ (t.state z.castSucc).1.val := card_image_le.trans (by simp)
  have sb : B.card ≤ (t.arrivals z).val - must (compulsory c z) := card_image_le.trans (by simp)
  have sc : C.card ≤ must (compulsory c z) := card_image_le.trans (by simp)
  omega

theorem end_count (z : Fin 11) :
    (actualSet k r v (z.val+1)).card = (t.state z.succ).1.val := by
  rw [(ok.counts z).2.1,actualSet,Nat.mul_succ]
  rfl

#print axioms runs_size
#print axioms end_count
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
