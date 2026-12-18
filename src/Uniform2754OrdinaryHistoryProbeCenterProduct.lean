import Uniform2754OrdinaryHistoryProbeCenterRow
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

namespace Center
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N : Type} [Fintype N] [DecidableEq N] (L : N → Row p w)

def pool := Fintype.piFinset fun i => (L i).pool
def total := ∏ i,(L i).M / 256
def words (p : X → Path) (x : N → X) (i : N) : Word := tailBits (p (x i)) 0

theorem totalLow : 0 ≤ total L := by
  apply prod_nonneg
  intro i _
  exact div_nonneg ((Nat.cast_nonneg _).trans (sparseCount (L i).cap)) (by norm_num)

theorem fiber (b : N → Word) :
    (((pool L).filter fun x => words p x=b).card:ℚ) ≤ total L := by
  let V := fun i => (L i).pool.filter fun x => tailBits (p x) 0=b i
  have sub : ((pool L).filter fun x => words p x=b) ⊆ Fintype.piFinset V := by
    intro x hx
    obtain ⟨a,c⟩ := mem_filter.mp hx
    exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr
      ⟨Fintype.mem_piFinset.mp a i,congrFun c i⟩
  have t : (((pool L).filter fun x => words p x=b).card:ℚ) ≤
      ((Fintype.piFinset V).card:ℚ) := by exact_mod_cast card_le_card sub
  rw [Fintype.card_piFinset,Nat.cast_prod] at t
  exact t.trans (prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => wordBound (L i) (b i))

theorem productBound (f : (N → Word) → ℚ) (low : ∀ i,0 ≤ f i) :
    (∑ x ∈ pool L,f (words p x)) ≤ ∑ b,total L * f b := by
  rw [←sum_fiberwise_of_maps_to (show ∀ x ∈ pool L,words p x ∈
    (univ : Finset (N → Word)) from fun _ _ => mem_univ _)]
  apply sum_le_sum
  intro b _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fiber L b) (low b))
  rw [←nsmul_eq_mul,←sum_const]
  exact le_of_eq (sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2)
#print axioms productBound
end Center
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
