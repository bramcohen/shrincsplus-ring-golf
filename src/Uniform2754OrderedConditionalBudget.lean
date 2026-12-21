import Uniform2754OrderedConditionalRoute
import Uniform2754OrderedNearRows
namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Batch

open Paired.Forest.Single Paired.Forest.Single.Prefix
open Contacts Paths Paired.Forest Paired.Forest.Single.Native Partial Paired Paired.Cut
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Short2755.Primary.RootGame.Alias29.Reentry.Cover (Tile)

variable {n j B : ℕ} {k : Fin 3} {m : Fin 9} {S : Schedule}
    {z : Core k} {A : Fin n → Finset (Core k)} {s : Ranks (Fin n)}
    {x : Ticket} {b : Bucket n}
open Return.OrbitBill

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
variable {g : List Tile} {d : ℕ}

open Continuing

variable {T : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    {st : Fin n → Paired.Status} {date : Fin n → ℤ} {inner : Fin n}


namespace Conditional

def hasBudget (k : Fin 3) (n : ℕ) (p : Fin 44) (B : ℕ) (m : Fin 9)
    (V : (Fin n → Paired.Status) → ℚ) :=
  ∀ (z : Core k) (s : Ranks (Fin n)) (A : Fin n → Finset (Core k)) (M : Fin n → ℚ)
    (st : Fin n → Paired.Status) (date : Fin n → ℤ) (inner : Fin n),
    LivePacket k A (routeOf k z) p.val M st date inner →
    ∃ (x : Ticket) (R : ∀ g : List Tile, (Fin g.length ↪ Fin n) → ℚ),
      (∀ g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span p.val) (m.val+3),
        ∀ f, 0 ≤ R g f ∧ residual p B z s A x g f ≤ R g f) ∧
      (∑ g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span p.val) (m.val+3),
        ∑ f, markers (p.val+1) (4*B-(p.val+1)) st g f * R g f) ≤ V st

theorem routed_of_budget {V : (Fin n → Paired.Status) → ℚ} {p : Fin 44}
    (lo : 27 ≤ p.val+1) (hi : p.val+1 ≤ 32) (hl : 4*B-(p.val+1) ≤ 3)
    (short : m.val < 8) (h : hasBudget k n p B m V) : routed k n p B m V := by
  intro z s A M st date inner packet
  obtain ⟨x,R,dom,price⟩ := h z s A M st date inner packet
  have nn (a : Fin n) : 0 ≤ M a := (Nat.cast_nonneg _).trans (packet.stage a).mass
  have pos : 0 ≤ (∏ a, M a) / (Fintype.card (Fin n → Core k) : ℚ) :=
    div_nonneg (prod_nonneg (fun a _ => nn a)) (Nat.cast_nonneg _)
  refine ⟨x,?_⟩
  rw [←div_mul_eq_mul_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left price pos)
  rw [mul_sum]
  apply sum_le_sum
  intro g hg
  obtain ⟨len,legal⟩ := Cover.route_bounds (min_le_left _ _) (List.mem_toFinset.mp hg)
  rw [mul_sum]
  apply sum_le_sum
  intro f _
  exact pricedRoute p f packet lo hi hl (by omega) (fun i => by
    have r := (legal _ (List.get_mem g i)).1
    omega) (dom g hg f).1 (dom g hg f).2
#print axioms routed_of_budget
end Conditional
end
end Uniform2754.PriceBridge.OrderedReserve
