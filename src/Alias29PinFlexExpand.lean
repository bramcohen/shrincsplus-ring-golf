import Alias29PinAllTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

def centers (g : H → Status) := univ.filter fun j => (g j).live=true
def others (g : H → Status) := univ.filter fun j => ¬ (g j).live=true
def weight (W : H → Bool → ℚ) (g : H → Status) (s : Finset H) :=
  (∏ j ∈ centers g,W j false)*(∏ j ∈ s,W j true)*(∏ j ∈ others g \ s,W j false)
def piece (P : Bool → ℚ) (c : Bool) (y z : Series8) :=
  if c then C8 (P false)*y else C8 (P false)+C8 (P true)*z
theorem expand (W : H → Bool → ℚ) (g : H → Status) (y z : Series8) :
    (∏ j,piece (W j) (g j).live y z) =
    ∑ s ∈ (others g).powerset,C8 (weight W g s) * (y^(centers g).card * z^s.card) := by
  have h : (∏ j ∈ centers g,piece (W j) (g j).live y z) =
      ∏ j ∈ centers g,(C8 (W j false)*y) := by
    apply prod_congr rfl
    intro j hj
    exact if_pos (mem_filter.mp hj).2
  have k : (∏ j ∈ others g,piece (W j) (g j).live y z) =
      ∏ j ∈ others g,(C8 (W j true)*z+C8 (W j false)) := by
    apply prod_congr rfl
    intro j hj
    rw [piece,if_neg (mem_filter.mp hj).2,add_comm]
  rw [←prod_filter_mul_prod_filter_not univ (fun j => (g j).live=true)]
  change (∏ j ∈ centers g,_) * (∏ j ∈ others g,_) = _
  rw [h,k,prod_add,mul_sum]
  apply sum_congr rfl
  intro s _
  simp only [prod_mul_distrib,prod_const,weight,map_mul,map_prod]
  ring
#print axioms expand

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
