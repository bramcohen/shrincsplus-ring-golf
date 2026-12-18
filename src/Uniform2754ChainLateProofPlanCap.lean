import Uniform2754ChainLateProofOrigins
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable (k : Fin 3) (hn : 0<n) (hj : j<44) (x : Ticket)
def admissibleStops (y : Bucket n) (a : Schedule n j) (r : Fin n → ℕ) :=
  supports k x y a ∧ respects k x y r a ∧ ∀ i, stopped k x a i (y i) (r i)

def netCharge (y : Bucket n) (j : ℕ) (r : Fin n → ℕ) (s : Finset (Fin n)) :=
  (∏ i, rawFactor k x (y i) j (r i)) / ∏ i ∈ s, rawFactor k x (y i) j (r i)

def affordable (y : Bucket n) (j : ℕ) (r : Fin n → ℕ) (amount : ℚ) :=
  ∃ s : Finset (Fin n), (∀ i ∈ s, 1 < rawFactor k x (y i) j (r i)) ∧
    Set.InjOn (fun i => (r i-1)/4) (↑s) ∧ netCharge k x y j r s ≤ amount

theorem discount {H : Region n} {y : Bucket n}
    (m : H ∈ regions k hn hj x) (h : H y) (price : ℚ)
    (paid : affordable k x y j (ends k hn hj x H) price) :
    premiumFor k hn hj x H ≤ price := by
  obtain ⟨b,_,g⟩ := builtFrom k hn hj x m
  have hit : history (representative k hn hj x H).H y := by
    rw [(represents k hn hj x m).1]
    exact h
  obtain ⟨s,extra,distinct,cost⟩ := paid
  exact (feeUpper hn g hit s extra distinct).trans cost

def routeSet (p : Profile) (y : Bucket n) :=
  (overlaps k hn hj x p y).image (planFor k hn hj x)

theorem coverPlan (p : Profile) (y : Bucket n) (T : Finset (Schedule n j))
    (price : Schedule n j → ℚ) (nn : ∀ a ∈ T, 0 ≤ price a)
    (contains : routeSet k hn hj x p y ⊆ T)
    (upper : ∀ a ∈ routeSet k hn hj x p y, ∀ r, admissibleStops k x y a r →
      affordable k x y j r (price a)) :
    tally k hn hj p x y ≤ ∑ a ∈ T, price a := by
  let S := overlaps k hn hj x p y
  have mem {H} (e : H ∈ S) : H ∈ regions k hn hj x ∧ H y :=
    ⟨(mem_filter.mp (mem_filter.mp e).1).1,(mem_filter.mp e).2⟩
  have inj : Set.InjOn (planFor k hn hj x) (↑S) := by
    intro H h G g eq
    exact uniquePlan k hn hj x (mem h).1 (mem g).1 (mem h).2 (mem g).2 eq
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg contains (fun a ha _ => nn a ha))
  unfold routeSet
  rw [sum_image inj]
  apply sum_le_sum
  intro H m
  obtain ⟨hh,hit⟩ := mem m
  refine discount k hn hj x hh hit _ (upper _ (mem_image_of_mem _ m) _ ?_)
  exact assignedPlan k hn hj x hh hit
#print axioms coverPlan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
