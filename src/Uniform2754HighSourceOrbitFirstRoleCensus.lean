import Uniform2754HighSourceOrbitFirstRoleCount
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

def totalCensus (n t B m : ℕ) (p : ℚ) (z : Scale) (s : Finset Spot) (C : ℕ → ℚ) :=
  ∑ h∈range (n+1),C h * (price p B m * base t B ^ h) * priceLabels n t B h z s

namespace Chart
variable (W : Finset (Chart n k a t B))

def enough (s : Finset Spot) (f : FrameOf) (g : ℤ)
    (M : (↥s ↪ Fin n) → ℚ) (C : ℕ → ℚ) :=
  ∀ d : ↥s ↪ Fin n, ∀ U : Finset (Fin n),
  (∑ c∈same W d U,c.bare f g) ≤ M d * C U.card * U.card.factorial

theorem census (z : Scale) (zero : ∀ r,z.V r 0=0)
    (m : ℕ) {p : ℚ} (h : 0 ≤ p)
    {M : (↥s ↪ Fin n) → ℚ} {C : ℕ → ℚ} (coeff : enough W s f g M C)
    (d : ↥s ↪ Fin n) :
    (∑ c∈pinned W d,c.amount f g m p z) ≤ M d * totalCensus n t B m p z s C := by
  rw [degree,totalCensus,mul_sum]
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

theorem complete (z : Scale) (zero : ∀ r,z.V r 0=0)
    (m : ℕ) {p : ℚ} (h : 0 ≤ p)
    {M : (↥s ↪ Fin n) → ℚ} {C : ℕ → ℚ} (coeff : enough W s f g M C)
    (pick : ∀ c∈W,∃ d : ↥s ↪ Fin n,c.D=schedule d) :
    (∑ c∈W,c.amount f g m p z) ≤ (∑ d,M d) * totalCensus n t B m p z s C := by
  rw [sum_mul]
  exact (split W z m h pick).trans (sum_le_sum fun d _ => census W z zero m h coeff d)
end Chart

theorem Plan.priced {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n}
    (d : Plan n k r j i y xs) (z : Scale) (zero : ∀ r,z.V r 0=0)
    (m : ℕ) {p : ℚ} (h : 0 ≤ p)
    {M : (↥s ↪ Fin n) → ℚ} {C : ℕ → ℚ}
    (coeff : Chart.enough (d.book s B) s d.frame d.w.width M C) :
    d.gate s B m p z ≤ (∑ a,M a) * totalCensus n (j+12) B m p z s C := by
  refine Chart.complete _ z zero m h coeff ?_
  intro c v
  obtain ⟨x,b,_,_,l,u,S,w,a,e,rfl⟩ := d.bookActual _ v
  exact ⟨a,rfl⟩
#print axioms Plan.priced
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
