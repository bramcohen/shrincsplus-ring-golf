import Uniform2754HighSourceOrbitFirstRoleMarkers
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
namespace Chart
variable (W : Finset (Chart n k a t B))

def bare (c : Chart n k a t B) (f : FrameOf) (g : ℤ) :=
   (probability c.H / 2^c.bs.length) *
    (probability (history (held k f t g c.A c.D)) /
      ∏ i∈c.S,(2:ℚ)^(c.v i).bits.length)

theorem plainNN (z : Scale) (D : Fin n → Option Spot) (t B : ℕ) (S : Finset (Fin n)) :
    0 ≤ plain t B S (fun r i => z.V r (stamp D i)) := by
  unfold plain
  exact add_nonneg zero_le_one (sum_nonneg fun U _ =>
    div_nonneg (prod_nonneg fun _ _ => z.nn _ _) (by unfold discount;positivity))

theorem amountNN (c : Chart n k a t B) (m : ℕ) {p : ℚ} (h : 0 ≤ p) (z : Scale) :
    0 ≤ c.amount f g m p z := by
  unfold amount price
  exact mul_nonneg (mul_nonneg (div_nonneg (probNN _) (by positivity)) (by positivity))
    (mul_nonneg (mul_nonneg (probNN _) (by unfold base;positivity)) (plainNN z _ _ _ _))

def same (d : ↥s ↪ Fin n) (U : Finset (Fin n)) :=
  W.filter (fun c => c.D=schedule d ∧ c.S=U)

def pinned (d : ↥s ↪ Fin n) := W.filter (fun c => c.D=schedule d)

theorem split (z : Scale) (m : ℕ) {p : ℚ} (h : 0 ≤ p)
    (pick : ∀ c∈W,∃ d : ↥s ↪ Fin n,c.D=schedule d) :
    (∑ c∈W,c.amount f g m p z) ≤
      ∑ d : ↥s ↪ Fin n,∑ c∈pinned W d,c.amount f g m p z := by
  simp_rw [pinned,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun c e => ?_
  obtain ⟨d,u⟩ := pick c e
  refine le_trans ?_ (single_le_sum (f:=fun o : ↥s ↪ Fin n =>
    if c.D=schedule o then c.amount f g m p z else 0) ?_ (mem_univ d))
  · rw [if_pos u]
  intro i _
  split
  · exact amountNN _ _ h _
  exact le_rfl

theorem degree (d : ↥s ↪ Fin n) (z : Scale) (m : ℕ) (p : ℚ) (f : FrameOf) (g : ℤ) :
    (∑ c∈pinned W d,c.amount f g m p z) =
    ∑ h∈range (n+1),∑ U∈(univ : Finset (Fin n)).powersetCard h,
      (∑ c∈same W d U,c.bare f g) *
      (price p B m * base t B ^ h * plain t B U (fun r i => z.V r (stamp (schedule d) i))) := by
  have map : ∀ c∈pinned W d,c.S ∈ (univ : Finset (Finset (Fin n))) := fun _ _ => mem_univ _
  rw [←sum_fiberwise_of_maps_to map,←powerset_univ,sum_powerset,card_univ,Fintype.card_fin]
  refine sum_congr rfl fun h _ => sum_congr rfl fun U u => ?_
  have eq : (pinned W d).filter (fun c => c.S=U) = same W d U := by
    ext c;simp [pinned,same,and_assoc]
  rw [eq,sum_mul]
  refine sum_congr rfl fun c e => ?_
  obtain ⟨v,l⟩ := (mem_filter.mp e).2
  unfold amount bare
  rw [v,l,(mem_powersetCard.mp u).2]
  ring
#print axioms degree
end Chart
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
