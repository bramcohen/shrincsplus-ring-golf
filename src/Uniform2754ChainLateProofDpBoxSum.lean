import Uniform2754ChainLateProofDpBox
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp

def inside (X : Ticket → Prop) (Y : Fin n → Ticket → Prop) (x : Ticket) (y : Bucket n) :=
  X x ∧ ∀ i, Y i (y i)

theorem box_average (X : Ticket → Prop) (Y : Fin n → Ticket → Prop) (c : ℚ) :
    avg (fun x => avg (fun y => if inside X Y x y then c else 0)) = boxMass X Y * c := by
  have eq (x : Ticket) (y : Bucket n) :
      (if inside X Y x y then c else 0) =
        Masks.ind (X x) * (∏ i, Masks.ind (Y i (y i))) * c := by
    by_cases hx : X x
    · by_cases hy : ∀ i, Y i (y i)
      · simp [inside,Masks.ind,hx,hy]
      · obtain ⟨i,hi⟩ := not_forall.mp hy
        have z : (∏ l, Masks.ind (Y l (y l))) = 0 :=
          prod_eq_zero (mem_univ i) (by simp [Masks.ind,hi])
        simp [inside,hx,z,show ¬∀ l, Y l (y l) from fun h => hi (h i)]
    · simp [inside,Masks.ind,hx]
  simp_rw [eq]
  unfold boxMass probability
  rw [←productMean (fun i y => Masks.ind (Y i y))]
  unfold avg
  simp only [←sum_mul,←mul_sum,←Finset.sum_div]
  ring

theorem disjoint_boxes {K : Type} (B : Finset K) (X : K → Ticket → Prop)
    (Y : K → Fin n → Ticket → Prop) (v : K → ℚ) (f : Ticket → Bucket n → ℚ)
    (nn : ∀ x y, 0 ≤ f x y)
    (unique : ∀ x y, ∀ b ∈ B, inside (X b) (Y b) x y →
      ∀ c ∈ B, inside (X c) (Y c) x y → b = c)
    (bound : ∀ x y, ∀ b ∈ B, inside (X b) (Y b) x y → v b ≤ f x y) :
    (∑ b ∈ B, boxMass (X b) (Y b) * v b) ≤ avg (fun x => avg (f x)) := by
  let g := fun b x y => if inside (X b) (Y b) x y then v b else 0
  have eq (b : K) : boxMass (X b) (Y b) * v b = avg (fun x => avg (g b x)) :=
    (box_average _ _ _).symm
  simp_rw [eq]
  rw [←average_sum B (fun b x => avg (g b x))]
  apply avgMono
  intro x
  rw [←average_sum B (fun b => g b x)]
  apply avgMono
  intro y
  by_cases h : ∃ b ∈ B, inside (X b) (Y b) x y
  · obtain ⟨b,m,hb⟩ := h
    rw [sum_eq_single_of_mem b m]
    · simpa [g,hb] using bound x y b m hb
    · intro c hc ne
      exact if_neg fun hit => ne (unique x y c hc hit b m hb)
  · push Not at h
    rw [sum_eq_zero fun b hb => if_neg (h b hb)]
    exact nn x y

#print axioms disjoint_boxes
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
