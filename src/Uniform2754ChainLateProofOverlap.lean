import Uniform2754ChainLateProofRowLimit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable (k : Fin 3) (hn : 0<n) (hj : j<44) (x : Ticket)
def premiumFor (H : Region n) :=
  let v := representative k hn hj x H
  (leave v (exactSnapshot v).keep).cost

def overlaps (p : Profile) (y : Bucket n) : Finset (Region n) :=
  ((regions k hn hj x).filter (fun H => regionLabel k hn hj x H = p)).filter fun H => H y

theorem regroup (p : Profile) :
    (∑ H ∈ (regions k hn hj x).filter (fun H => regionLabel k hn hj x H = p),
      regionWeight k hn hj x H) =
    avg (fun y => ∑ H ∈ overlaps k hn hj x p y, premiumFor k hn hj x H) := by
  let T := (regions k hn hj x).filter (fun H => regionLabel k hn hj x H = p)
  let f := fun (H : Region n) (y : Bucket n) => if H y then premiumFor k hn hj x H else 0
  have eq (H : Region n) : regionWeight k hn hj x H = avg (f H) := by
    change probability H * premiumFor k hn hj x H = _
    unfold probability avg
    rw [div_mul_eq_mul_div, sum_mul]
    apply congrArg (fun z : ℚ => z / (Fintype.card (Bucket n) : ℚ))
    apply sum_congr rfl
    intro y _
    by_cases e : H y <;> simp [Masks.ind,f,e]
  simp_rw [eq]
  change (∑ H ∈ T, avg (f H)) = avg (fun y => ∑ H ∈ T.filter (fun H => H y), premiumFor k hn hj x H)
  simp_rw [sum_filter]
  unfold avg
  rw [←sum_div,sum_comm]

theorem matchInjection (p : Profile) (y : Bucket n) :
    Set.InjOn (ends k hn hj x) (↑(overlaps k hn hj x p y)) := by
  intro H h G g eq
  obtain ⟨hh,a⟩ := mem_filter.mp (show H ∈ overlaps k hn hj x p y from h)
  obtain ⟨gg,b⟩ := mem_filter.mp (show G ∈ overlaps k hn hj x p y from g)
  exact sameEnds k hn hj x (mem_filter.mp hh).1 (mem_filter.mp gg).1 a b eq

theorem stopsUpper (p : Profile) (y : Bucket n) (T : Finset (Fin n → ℕ))
    (price : (Fin n → ℕ) → ℚ) (nn : ∀ t ∈ T, 0 ≤ price t)
    (eligible : ∀ H ∈ overlaps k hn hj x p y, ends k hn hj x H ∈ T)
    (bound : ∀ H ∈ overlaps k hn hj x p y, premiumFor k hn hj x H ≤ price (ends k hn hj x H)) :
    (∑ H ∈ overlaps k hn hj x p y, premiumFor k hn hj x H) ≤ ∑ t ∈ T, price t := by
  refine (sum_le_sum bound).trans ?_
  rw [←sum_image (matchInjection k hn hj x p y)]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr eligible) (fun t ht _ => nn t ht)
#print axioms stopsUpper
#print axioms regroup
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
