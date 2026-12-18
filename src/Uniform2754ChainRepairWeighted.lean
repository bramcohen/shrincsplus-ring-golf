import Uniform2754HighSourceOrbitFirstRoleRankRate
import Uniform2754HighSourceOrbitFirstRoleCensus
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {a B m : ℕ} {s : Finset Spot}
namespace Weighted
variable {I : Type} (W : Finset I) (pick : I → Chart n k a t B) (w : I → ℚ)
open Chart
def same (d : ↥s ↪ Fin n) (U : Finset (Fin n)) :=
  W.filter (fun c => (pick c).D=schedule d ∧ (pick c).S=U)

def pinned (d : ↥s ↪ Fin n) := W.filter (fun c => (pick c).D=schedule d)

theorem split (nn : ∀ i∈W,0≤w i) (z : Scale) (m : ℕ) {p : ℚ} (h : 0 ≤ p)
    (legal : ∀ c∈W,∃ d : ↥s ↪ Fin n,(pick c).D=schedule d) :
    (∑ c∈W,w c * (pick c).amount f g m p z) ≤
      ∑ d : ↥s ↪ Fin n,∑ c∈pinned W pick d,w c * (pick c).amount f g m p z := by
  simp_rw [pinned,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun c e => ?_
  obtain ⟨d,u⟩ := legal c e
  refine le_trans ?_ (single_le_sum (f:=fun o : ↥s ↪ Fin n =>
    if (pick c).D=schedule o then w c * (pick c).amount f g m p z else 0) ?_ (mem_univ d))
  · rw [if_pos u]
  intro i _
  split
  · exact mul_nonneg (nn _ e) (amountNN _ _ h _)
  exact le_rfl

theorem degree (d : ↥s ↪ Fin n) (z : Scale) (m : ℕ) (p : ℚ) (f : FrameOf) (g : ℤ) :
    (∑ c∈pinned W pick d,w c * (pick c).amount f g m p z) =
    ∑ h∈range (n+1),∑ U∈(univ : Finset (Fin n)).powersetCard h,
      (∑ c∈same W pick d U,w c * (pick c).bare f g) *
      (price p B m * base t B ^ h * plain t B U (fun r i => z.V r (stamp (schedule d) i))) := by
  have map : ∀ c∈pinned W pick d,(pick c).S ∈ (univ : Finset (Finset (Fin n))) := fun _ _ => mem_univ _
  rw [←sum_fiberwise_of_maps_to map,←powerset_univ,sum_powerset,card_univ,Fintype.card_fin]
  refine sum_congr rfl fun h _ => sum_congr rfl fun U u => ?_
  have eq : (pinned W pick d).filter (fun c => (pick c).S=U) = same W pick d U := by
    ext c;simp [pinned,same,and_assoc]
  rw [eq,sum_mul]
  refine sum_congr rfl fun c e => ?_
  obtain ⟨v,l⟩ := (mem_filter.mp e).2
  unfold Chart.amount Chart.bare
  rw [v,l,(mem_powersetCard.mp u).2]
  ring
def enough (s : Finset Spot) (f : FrameOf) (g : ℤ)
    (M : (↥s ↪ Fin n) → ℚ) (C : ℕ → ℚ) :=
  ∀ d : ↥s ↪ Fin n, ∀ U : Finset (Fin n),
  (∑ c∈same W pick d U,w c * (pick c).bare f g) ≤ M d * C U.card * U.card.factorial

theorem census (z : Scale) (zero : ∀ r,z.V r 0=0)
    (m : ℕ) {p : ℚ} (h : 0 ≤ p)
    {M : (↥s ↪ Fin n) → ℚ} {C : ℕ → ℚ} (coeff : enough W pick w s f g M C)
    (d : ↥s ↪ Fin n) :
    (∑ c∈pinned W pick d,w c * (pick c).amount f g m p z) ≤ M d * totalCensus n t B m p z s C := by
  rw [Weighted.degree,totalCensus,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [←markerPrice d z zero,Seam.Assignment.unordered j
    (fun U => plain t B U (fun r i => z.V r (stamp (schedule d) i)))]
  simp only [mul_sum]
  refine sum_le_sum fun U e => ?_
  have b := coeff d U
  rw [(mem_powersetCard.mp e).2] at b
  refine (mul_le_mul_of_nonneg_right b (mul_nonneg
    (mul_nonneg (show 0 ≤ price p B m by unfold price;positivity)
    (show 0 ≤ base t B ^ j by unfold base;positivity)) (plainNN z (schedule d) t B U))).trans ?_
  exact le_of_eq (by ring)

theorem complete (nn : ∀ i∈W,0≤w i) (z : Scale) (zero : ∀ r,z.V r 0=0)
    (m : ℕ) {p : ℚ} (h : 0 ≤ p)
    {M : (↥s ↪ Fin n) → ℚ} {C : ℕ → ℚ} (coeff : enough W pick w s f g M C)
    (legal : ∀ c∈W,∃ d : ↥s ↪ Fin n,(pick c).D=schedule d) :
    (∑ c∈W,w c * (pick c).amount f g m p z) ≤ (∑ d,M d) * totalCensus n t B m p z s C := by
  rw [sum_mul]
  exact (Weighted.split W pick w nn z m h legal).trans (sum_le_sum fun d _ => Weighted.census W pick w z zero m h coeff d)
theorem rateSum (f : FrameOf) (g : ℤ)
    (P : Population n → Prop) (base : ∀ c∈W,∀ z, (pick c).compatible f g z → P z) :
    (∑ c∈W,w c * (pick c).bare f g) = avg (fun z => Masks.ind (P z) * ∑ c∈W,w c * (pick c).rate f g z) := by
  simp_rw [bareRate,←Return.avgMultiple]
  rw [Chart.averageSum W (fun c z => w c * (pick c).rate f g z)]
  apply congrArg avg
  funext z
  rw [mul_sum]
  refine sum_congr rfl fun c m => ?_
  by_cases h : (pick c).compatible f g z
  · simp only [Masks.ind,if_pos (base c m z h),one_mul]
  simp only [rate,Masks.ind,if_neg h,zero_mul,mul_zero]
#print axioms complete
#print axioms rateSum
end Weighted
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
