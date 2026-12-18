import Uniform2754OrdinaryHistoryProbePickSelected
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness Wide.History2754.Witness.Repeated
open Wide.History2754.Witness.Discount (Selection)



open PhysicalRanks
variable {X : Type} [DecidableEq X]
    (q z : ℕ) (d : Fin 4) (r : H → Choice) (b : H → Run)
    (m : Paired.Mask) (s : Selection)
    (p : X → Path) (w : Path) (Z : H → Finset X)

def fullBid : Claim H := fun y U score i t =>
  ∑ a ∈ Fintype.piFinset (Wide.pairBox p (Pool.poolAt p w d Z y U score) w (i,t)),
    Wide.finalValue w (p ∘ a)

def quoted : Terminal H := fun y V score =>
  avg fun x : Row H 8 => auction q z d r b m x s (fullBid d p w Z) y V score

def rawLate (a : H → Path) (U : Finset H) :=
  Repeated.laterMass s.early s.fuel7 q z d m r b a w U *
    nextBill a w (fun x => fine8 q z b x s.late s.fuel8)

theorem rawBound (y : Option H) (V : Finset H) (score : H → ℕ)
    (P : Finset (H → X))
    (sub : P ⊆ Fintype.piFinset (Pool.poolAt p w d Z y (widen y V) score)) :
    (∑ a ∈ P,rawLate q z d r b m s w (p ∘ a) (widen y V)) ≤
      quoted q z d r b m s p w Z y V score := by
  unfold rawLate nextBill quoted avg
  simp only [←mul_div_assoc,mul_sum,←sum_div]
  rw [sum_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  let E := Repeated.remaining s.early s.fuel7 q z d m r b (widen y V)
  let G := fine8 q z b x s.late s.fuel8
  have matchEarly (a : H → Path) :
      Repeated.laterMass s.early s.fuel7 q z d m r b a w (widen y V) =
        ∑ e ∈ E.choices,if Witness.kept a w 28 e.1 then e.2 else 0 := by
    unfold Repeated.laterMass
    apply sum_congr rfl
    intro e _
    split
    · rename_i h
      rw [if_pos (show Witness.kept a w 28 e.1 from h)]
    rename_i h
    rw [if_neg (show ¬ Witness.kept a w 28 e.1 from h)]
  simp_rw [matchEarly]
  exact shelf p w _ P sub E.choices G.choices E.low G.low
    (fun a => Wide.finalValue w (p ∘ a)) (fun a => Wide.finalNN w (p ∘ a))

#print axioms rawBound
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
