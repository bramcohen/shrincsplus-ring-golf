import Uniform2754IncompletePrefixReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Forest

variable {g d l y : ℤ} {b : ℕ}

theorem doubleArcs (g : ℤ) {z : Spot} (age : z.1 < b) :
    (arcs g (b+1)).left z = 2 * (arcs g b).left z ∧
    (arcs g (b+1)).right z = 2 * (arcs g b).right z := by
  have period : b+1-z.1-1 = (b-z.1-1)+1 := by omega
  simp only [arcs,Cover.L,period,size_succ]
  constructor
  · rw [show (2*z.2-1)*(2*size (b-z.1-1)) =
        2*((2*z.2-1)*size (b-z.1-1)) by ring]
    omega
  rw [show (2*z.2+1)*(2*size (b-z.1-1)) =
      2*((2*z.2+1)*size (b-z.1-1)) by ring,
    show g*(2*size b) = 2*(g*size b) by ring]
  omega

theorem coarseMoves (g d l y : ℤ) (b : ℕ) :
    moves g b (d/2) (l/2) y =
      (moves g (b+1) d l (2*y)).filter (fun z => z.1 < b) := by
  ext z
  simp only [moves,mem_filter,slotsMem]
  by_cases age : z.1 < b
  · rw [(doubleArcs g age).1,(doubleArcs g age).2,size_succ,
      show g*(2*size b) = 2*(g*size b) by ring]
    omega
  omega

theorem replaySplit (g d : ℤ) (b : ℕ) (w : Spot → ℚ)
    (c : ℕ) (l y : ℤ) (r : ℕ) :
    replay g (b+1) d w c l (2*y) false r -
      replay g (b+1) d w c l (2*y) true r =
      replay g b (d/2) w c (l/2) y false r := by
  induction c generalizing l y r with
  | zero =>
    simp only [replay,size_succ,show g*(2*size b) = 2*(g*size b) by ring]
    simp [show 2*(g*size b) ≤ 2*y+d ↔ g*size b ≤ y+d/2 by omega]
  | succ c ih =>
    rw [replay,replay,replay,coarseMoves,sum_filter,←sum_sub_distrib]
    apply sum_congr rfl
    intro z hz
    have lt := ((slotsMem _).mp (mem_filter.mp hz).1).1
    by_cases age : z.1 < b
    · rw [if_pos age,(doubleArcs g age).2]
      have e := ih (2*y+d) ((arcs g b).right z)
      rw [show (2*y+d)/2 = y+d/2 by omega] at e
      have ne : z.1+1 ≠ b+1 := by omega
      rw [show decide (z.1+1 ≠ b+1) = true from decide_eq_true ne]
      cases r with
      | zero => simpa only [liftMark,Bool.true_and,Bool.false_and] using e 0
      | succ r =>
        simp only [liftMark,Bool.true_and,Bool.false_and]
        rw [←e r,←e (r+1)]
        ring
    rw [if_neg age]
    simp [show z.1+1 = b+1 by omega]

#print axioms replaySplit
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
