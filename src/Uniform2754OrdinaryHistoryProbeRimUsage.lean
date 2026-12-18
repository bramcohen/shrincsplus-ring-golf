import Uniform2754OrdinaryHistoryProbeRimPast
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {u : ↥(entire w)} {P Q : Finset Probe}

theorem priced (tot : ∑ j,v j=1) (h : past S P t) (time : t ≤ 36+u.val.1.val) :
    Center.occupancy v S w ranks (P ∪ Q) u =
      if stopped P w (36+u.val.1.val) u.val.2 then 1 else Center.occupancy v S w ranks Q u := by
  have k (z : Pattern u.val) (j : J) :
      (∀ q ∈ P,q ∉ recorded w ranks S (some ⟨u,z⟩,j)) ↔
      ¬stopped P w (36+u.val.1.val) u.val.2 := by
    simpa using not_congr (earlier ranks h time z j)
  by_cases b : stopped P w (36+u.val.1.val) u.val.2
  · simp only [Center.occupancy,forall_mem_union,k,b,not_true_eq_false,false_and,
      if_false,if_true,←sum_div,tot,sum_const,card_univ,nsmul_eq_mul,Pattern]
    rw [Fintype.card_prod,PhysicalRanks.cardColumn]
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_pow]
    rw [mul_comm (1020:ℚ),mul_one,div_self (by positivity)]
  simp only [Center.occupancy,forall_mem_union,k,b,not_false_eq_true,true_and,if_false]

theorem outsideFee (hi : t ≤ 44) (time : t ≤ 36+u.val.1.val)
    (later : ∀ q ∈ Q,future t q)
    (out : ¬insideFrame w t (36+u.val.1.val) u.val.2) :
    Center.occupancy v S w ranks Q u=0 := by
  apply sum_eq_zero
  intro z _
  apply sum_eq_zero
  intro j _
  apply if_pos
  intro q hq g
  obtain ⟨a,k,f⟩ := reportExist u z
  have b := (mem_filter.mp g).1
  rw [←f] at g
  exact out (service f time hi ((exactRecord k b).mp g) (later q hq))
#print axioms priced
#print axioms outsideFee
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
