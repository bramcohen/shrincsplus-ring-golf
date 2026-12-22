import Uniform2754IncompleteD1SweepIndex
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
namespace Stem.D1

open Forest
namespace SweepIndex

/-- Strip powers of two from a positive endpoint to obtain its level and slot. -/
def locate : ℕ → ℤ → Spot
  | 0, _ => (0,0)
  | n+1, i => if i % 2 = 0 then locate n (i/2) else (n,(i+1)/2)

theorem locateOdd (j n : ℕ) (x : ℤ) :
    locate (j+n+1) ((2*x-1)*size n) = (j,x) := by
  induction n with
  | zero =>
    rw [Nat.add_zero,locate]
    change (if (2*x-1)*1 % 2 = 0 then _ else _) = _
    rw [if_neg (by omega)]
    change (j,((2*x-1)*1+1)/2) = (j,x)
    congr 1
    omega
  | succ n ih =>
    rw [locate,size_succ,←mul_assoc,mul_comm _ (2:ℤ),mul_assoc]
    rw [if_pos (by omega),show 2*((2*x-1)*size n)/2 = (2*x-1)*size n by omega]
    exact ih

def checkedPick (g : ℤ) (b : ℕ) (i : ℤ) : Option Spot :=
  let z := locate b i
  if z.1 < b ∧ 0 ≤ z.2 ∧ z.2 ≤ g*size z.1 ∧ (arcs g b).left z = i then some z else none

def lowerEnd (g : ℤ) (b : ℕ) (y : ℤ) :=
  if y = g*size b then 0 else
    let z := locate b y
    Cover.L b z.1 (z.2-1)

theorem locateAt {b j : ℕ} (hj : j < b) (x : ℤ) :
    locate b ((2*x-1)*size (b-j-1)) = (j,x) := by
  have h := locateOdd j (b-j-1) x
  rw [show j+(b-j-1)+1 = b by omega] at h
  exact h

def dyadic (g : ℤ) (b : ℕ) : SweepIndex g b where
  low := lowerEnd g b
  pick := checkedPick g b
  lower := by
    rintro ⟨j,x⟩ hz
    have hj := ((slotsMem _).mp hz).1
    change j < b at hj
    change lowerEnd g b (min (g*size b) ((2*x+1)*size (b-j-1))) ≤ Cover.L b j x
    rw [lowerEnd]
    split
    · exact le_max_left _ _
    · rename_i h
      rw [min_eq_right (le_of_not_ge (fun e => h (min_eq_left e)))]
      rw [show 2*x+1 = 2*(x+1)-1 by omega,locateAt hj]
      simp
  complete := by
    rintro ⟨j,x⟩ hz pos
    obtain ⟨hj,lo,hi⟩ := (slotsMem _).mp hz
    change j < b at hj
    have e : (arcs g b).left (j,x) = (2*x-1)*size (b-j-1) := by
      change 0 < max 0 ((2*x-1)*size (b-j-1)) at pos
      change max 0 ((2*x-1)*size (b-j-1)) = _
      exact max_eq_right (by omega)
    have loc : locate b ((arcs g b).left (j,x)) = (j,x) := by rw [e,locateAt hj]
    simp only [checkedPick,loc]
    exact if_pos ⟨hj,lo,hi,True.intro⟩
  sound := by
    intro i z pick
    simp only [checkedPick] at pick
    split at pick
    · rename_i ok
      cases pick
      exact ⟨(slotsMem _).mpr ⟨ok.1,ok.2.1,ok.2.2.1⟩,ok.2.2.2⟩
    · contradiction

#print axioms dyadic
end SweepIndex
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
