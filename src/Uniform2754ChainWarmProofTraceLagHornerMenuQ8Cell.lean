import Uniform2754ChainWarmProofTraceLagHornerMenuQ8
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws


namespace EightMenu
open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu.Scalar.Direct.General
set_option maxHeartbeats 250000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 100000
open Forward.RoundedRates.Direct.Inverse.Frames

def abstractMask (f g s p y : ℕ) :=
  Tight.loop (fun r => sparseCell 8 p y s r .short
    (fun a h => readUpper (left f a) h)
    (fun e j => readUpper (right g e) (s*(e+1)+j))) 9

theorem smallSparse {p y s r : ℕ} (budget : p+s ≤ 8)
    {b : Region} (other : b ≠ .short) (F G : ℕ → ℕ → ℕ) :
    sparseCell 8 p y s r b F G = 0 := by
  simp only [sparseCell,Tight.loopEq]
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro h hh
  rw [mem_range] at ha hh
  split
  · cases b with
    | short => contradiction
    | early => simp [leftWeight,Region.left,show ¬12<a by omega]
    | late => simp [rightWeight,Region.right,show ¬12<p-a+s+r by omega]
  rfl

theorem menuCap {d : Fin 4} {k l p y s : ℕ} {m w : Mask}
    (hk : k+p ≤ 8) (hs : s ≤ k)
    (hf : Front d m) (hg : Back (lateClass w l) w) :
    menuNat 8 d ((k,l,m,w),s,p,y) ≤ abstractMask m.card (key w) s p y := by
  simp only [menuNat,abstractMask,Tight.loopEq]
  rw [sum_eq_single_of_mem Region.short (by simp)]
  · simp only [show Region.short.high = false by simp [Region.high]]
    apply sum_le_sum
    intro r _
    apply raisedCell
    · intro a ha h hh
      simp only [frontRow,show ¬13≤(8:ℕ) by decide,false_and,if_false]
      exact hf k a h (by omega) hh
    intro e he hse j hj
    simp only [backRow,show ¬13≤(8:ℕ) by decide,false_and,if_false]
    exact hg s e j (by omega) hse hj
  intro b _ hb
  apply sum_eq_zero
  intro r _
  exact smallSparse (by omega) hb _ _

#print axioms menuCap


def upperMask (f g s p y : ℕ) :=
  Tight.loop (fun r => Tight.loop (fun a => Tight.loop (fun h =>
    let e := p-a+s+r
    let j := y-(h-r)
    if r ≤ h ∧ a ≤ p ∧ h-r ≤ y ∧ j ≤ e then
      (raiseTicket 8 a (readUpper (left f a) h) * h.choose r) *
      (raiseTicket 8 e (readUpper (right g e) (s*(e+1)+j)) * (e-s).descFactorial r)
    else 0) (a+1)) 9) 9

theorem maskLe (f g s p y : ℕ) : abstractMask f g s p y ≤ upperMask f g s p y := by
  simp only [abstractMask,upperMask,sparseCell,Tight.loopEq]
  iterate 3
    apply sum_le_sum
    intro t _
  split
  · apply Nat.mul_le_mul
    · apply Nat.mul_le_mul_left
      unfold leftWeight
      split <;> simp
    apply Nat.mul_le_mul_left
    unfold rightWeight
    split <;> simp
  exact le_rfl
#print axioms maskLe
