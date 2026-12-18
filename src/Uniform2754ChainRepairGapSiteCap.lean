import Uniform2754ChainRepairGapExactRegion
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


namespace Grouped

def excess (a : Shape) (u : Spot) (b : ℚ) :=
  ∑ z∈slotsHere a.g a.h,max (SheetMass.slotRate a.y u z - b) 0

def ceiling (a : Shape) (b : ℕ → Spot → ℚ) (k : ℕ) (u : Spot) :=
  k * b k u + excess a u (b k u)

theorem ceilingNN {b : ℕ → Spot → ℚ} (a : Shape)
    (h : ∀ k u,0 ≤ b k u) (k : ℕ) (u : Spot) : 0 ≤ ceiling a b k u :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (h _ _))
    (sum_nonneg fun _ _ => le_max_right ..)

theorem topSites {a : Shape} (b : ℕ → Spot → ℚ) {s : Finset Spot}
    (sub : s⊆slotsHere a.g a.h) (u : Spot) :
    (∑ z∈s,SheetMass.slotRate a.y u z) ≤ ceiling a b s.card u := by
  rw [ceiling,←sub_le_iff_le_add',←nsmul_eq_mul,←sum_const,←sum_sub_distrib]
  exact (sum_le_sum (fun _ _ => le_max_left _ 0)).trans
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_right ..))

theorem exactTop {a : Shape} {b : ℕ → Spot → ℚ} {s : Finset Spot}
    (sub : s⊆slotsHere a.g a.h) {u : Spot}
    (paid : ∀ z∈s,b s.card u ≤ SheetMass.slotRate a.y u z)
    (rest : ∀ z∈slotsHere a.g a.h,z∉s → SheetMass.slotRate a.y u z ≤ b s.card u) :
    (∑ z∈s,SheetMass.slotRate a.y u z) = ceiling a b s.card u := by
  rw [ceiling,excess,←sum_subset sub (fun z hz hn => max_eq_right (sub_nonpos.mpr (rest _ hz hn))),
    ←nsmul_eq_mul,←sum_const,←sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  rw [max_eq_left (sub_nonneg.mpr (paid _ hz))]
  ring
#print axioms exactTop
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

