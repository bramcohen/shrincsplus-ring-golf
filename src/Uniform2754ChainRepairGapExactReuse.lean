import Uniform2754ChainRepairGapRaisedBounds
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
def reuse (B : Spot → ℚ) (f : ℕ → ℚ) : List Spot → ℕ → ℚ
  | [], r => f r
  | u::l, r => reuse B f l r + (if r=0 then 0 else B u) * reuse B f l (r-1)

theorem reuseNN {B : Spot → ℚ} {f : ℕ → ℚ} (b : ∀ u,0 ≤ B u)
    (nn : ∀ h,0 ≤ f h) (l : List Spot) (r : ℕ) :
    0 ≤ reuse B f l r := by
  induction l generalizing r with
  | nil => exact nn _
  | cons u l ih => exact add_nonneg (ih _) (mul_nonneg (by split;exact le_rfl;exact b _) (ih _))

theorem reuseBound {B : Spot → ℚ} {f v : ℕ → ℚ} {y : ℤ}
    (b : ∀ u,0 ≤ B u) (nn : ∀ h,0 ≤ v h) (l : List Spot) (s : Finset Spot)
    (sites : ∀ u∈l, (∑ z∈s,slotRate y u z) ≤ B u)
    (price : ∀ r ≤ s.card,f r ≤ v r) :
    expand f (slotRate y) l s ≤ reuse B v l s.card := by
  induction l generalizing s with
  | nil => exact price _ le_rfl
  | cons u l ih =>
    rw [expand,reuse]
    refine add_le_add (ih s (fun t h => sites t (List.mem_cons_of_mem _ h)) price) ?_
    by_cases empty : s.card=0
    · rw [if_pos empty,zero_mul,card_eq_zero.mp empty,sum_empty]
    rw [if_neg empty]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (sites u (List.mem_cons_self ..))
      (reuseNN b nn _ _))
    rw [sum_mul]
    refine sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (followNN ..)
    rw [←card_erase_of_mem hz]
    refine ih _ (fun t h => le_trans ?_ (sites t (List.mem_cons_of_mem _ h)))
      (fun r h => price r (h.trans (card_le_card (erase_subset _ _))))
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun a _ _ => followNN ..)
#print axioms reuseBound
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

