import Alias29ContactsPairFictitious
import Alias29ContactsPairLinear
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10800
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status}
  {w : Window} (p : Palette 11 g w)

def lastFactor (w : Window) (q : ℕ) :=
  (totalSum w q Status.pairRate)^2 - totalSum w q (fun s => s.pairRate^2)

def terms (q : ℕ) (w : Window) (i d : Bool) :=
  ∑ t : Column, PhysicalRanks.uniform t * ∑ m : Masks.Mask, Masks.sign m *
    (totalView w q (fun s => PhysicalRanks.price (oneKey t m) s.live.toNat s.guardRate) *
      (if i then fixedAvoid d false t m else 1))

theorem termsTrue (d : Bool) :
    withInner (surrogate p) d = terms (Fintype.card H) w true d := by
  unfold withInner terms
  apply sum_congr rfl
  intro t _
  congr 1
  apply sum_congr rfl
  intro m _
  rw [←viewProduct p,if_pos rfl]

theorem termsFalse (d : Bool) :
    roleFee (surrogate p) (fun _ => none) d = terms (Fintype.card H) w false d := by
  simp only [roleFee,endRate,prod_const_one,one_mul,mixedCost,discount,terms,Bool.false_eq_true,
    ↓reduceIte,mul_one]
  apply sum_congr rfl
  intro t _
  congr 1
  apply sum_congr rfl
  intro m _
  rw [←viewProduct p]

def terminal (q : ℕ) (i j : Bool) (w : Window) :=
  avg fun d => if i then lastFactor w q * terms q w true d
               else if j then terms q w false d else 0

theorem terminalBound (h : Fits 11 g w) (i j : Bool) :
    average finalFee i j g ≤ terminal (Fintype.card H) i j w := by
  obtain ⟨p⟩ := colorAll h
  apply avgMono
  intro d
  apply le_trans (moreFinal p d i j)
  cases i
  · simp [finalFee,termsFalse]
  apply le_trans (finalPair (surrogate p) d j)
  rw [termsTrue p,pairFee,lastFactor,←viewSum p,←viewSum p,if_pos rfl]
#print axioms terminalBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
