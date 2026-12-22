import Uniform2754IncompleteD1PoolPrice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix

variable {n t : ℕ} {r : Row} {s : State} {B : Finset (Fin n)} {d : Fin n → ℕ}
variable (price : Price) (f : State → ℚ) (m : Marks) (next : ℕ) (a b : Bool)

theorem actionValueNN (r : Row) (t : ℕ) (s : State) (v : Move)
    (nn : ∀ z, 0 ≤ f z) : 0 ≤ actionValue price r t f s m v := by
  apply mul_nonneg _ (nn _)
  unfold multiplier
  dsimp only
  split <;> positivity

theorem directSum (inv : Inventory r t s B d) (nn : ∀ z, 0 ≤ f z)
    (age : oldEnough r t a 9 = true) :
    ∑ i ∈ candidates r t B d a,
      directCost price r t f s m next a (point r.width t 2049 (d i == 0))
        (point r.width t 1024 (d i == 0)) ≤ directPart price r t f s m next a := by
  have cap (dist : ℕ) :
      (∑ i ∈ candidates r t B d a, (point r.width t dist (d i == 0) : ℚ)) ≤
        (s.total r t a t dist (s.slots r a) : ℚ) := by
    exact_mod_cast candidateRate inv a t dist
  have rate (dist : ℕ) := div_le_div_of_nonneg_right (cap dist)
    (show (0:ℚ) ≤ unit by positivity)
  rw [directPart,if_pos age]
  simp only [directCost,sum_add_distrib,←sum_mul,←sum_div]
  apply add_le_add (add_le_add _ _) _
  · exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (add_le_add (rate _) (rate _)) (by norm_num))
      (actionValueNN price f m _ _ _ _ nn)
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (rate _) (by positivity))
      (actionValueNN price f m _ _ _ _ nn)
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (rate _) (by norm_num))
      (actionValueNN price f m _ _ _ _ nn)

theorem doubleSum (inv : Inventory r t s B d) (nn : ∀ z, 0 ≤ f z)
    (age : oldEnough r t b 8 = true) (size : 0 < secondSlots r s a b) :
    (∑ i ∈ candidates r t B d a, ∑ u ∈ (candidates r t B d b).erase i,
      (point r.width (t+1) 1024 (d i == 0) : ℚ) / unit *
      ((point r.width (t+1) 1023 (d u == 0) : ℚ) / unit) *
        actionValue price r t f s m (doubleMove s next a b)) ≤
      doublePart price r t f s m next a b := by
  rw [doublePart,if_pos (by simp [age,size])]
  simp only [←sum_mul,div_mul_div_comm,←sum_div]
  apply mul_le_mul_of_nonneg_right _ (actionValueNN price f m _ _ _ _ nn)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast pairRate inv a b

#print axioms directSum
#print axioms doubleSum
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
