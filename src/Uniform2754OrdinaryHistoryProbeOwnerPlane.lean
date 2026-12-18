import Uniform2754OrdinaryHistoryProbeOwnerAxes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

abbrev Atom (I X : Type) := Σ _ : I,(X × PhysicalRanks.Column) × Vector11
def domain (a : BidRow I p w q) : Finset (Atom I X) :=
  a.choices.sigma fun i => (a.pool i ×ˢ univ) ×ˢ univ

def fee (v : Vector11 → ℚ) (a : BidRow I p w q) (z : Atom I X) :=
  a.pay z.1 * v z.2.2 / 1020
def read (z : Atom I X) : Blend.Draw X Vector11 := (z.2.1.1,z.2.1.2,z.2.2)

theorem drawCons (v : Vector11 → ℚ) (a : BidRow I p w q) (L : List (BidRow I p w q))
    (f : List (Blend.Draw X Vector11) → ℚ) :
    BidRow.draws v (a::L) f =
      ∑ z ∈ domain a,fee v a z * BidRow.draws v L (fun y => f (read z :: y)) := by
  rw [BidRow.draws,domain,sum_sigma]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_product]
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_div,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [read,fee]
  ring

theorem productDraw (v : Vector11 → ℚ) (a : Fin n → BidRow I p w q)
    (f : List (Blend.Draw X Vector11) → ℚ) :
    BidRow.draws v (List.ofFn a) f =
      ∑ z ∈ Fintype.piFinset (fun k => domain (a k)),
      (∏ k,fee v (a k) (z k)) * f (List.ofFn (fun i => read (z i))) := by
  induction n generalizing f with
  | zero => rw [noAxes,sum_singleton];simp [BidRow.draws]
  | succ n ih =>
    rw [List.ofFn_succ,drawCons,axes]
    apply sum_congr rfl
    intro x _
    rw [ih,mul_sum]
    apply sum_congr rfl
    intro y _
    simp only [Fin.prod_univ_succ,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc]

#print axioms productDraw
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
