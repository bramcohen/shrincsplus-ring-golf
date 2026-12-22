import Uniform2754LightArrivalStripe

/-! UNTESTED. The arrival word at digit index zero needs no big-number computation. With radix `r = base`
the mass at `E = r`, `L = r^(q+1)` is one modulo `r` (every factor is `1 + (multiple of r)`), and `r > 1`
because the mass is positive, so `word ... 0 = 1` for every window (`word_zero`). Hence the arrival entry at
`n = 0, e = 0` is `1` for all windows (`arrival_zero`), and when no count remains (`q - k - x = 0`) the whole
arrival table check collapses to the single comparison `data 0 0 == 1` (`checkArrivalTable_zero`).
Core lemmas only. No `sorry`. -/
namespace JoinedAge.Gate

theorem mulOne {r a b : Nat} (ha : a % r = 1 % r) (hb : b % r = 1 % r) :
    (a * b) % r = 1 % r := by
  rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod, Nat.mul_one]

theorem powOne {r a : Nat} (ha : a % r = 1 % r) (n : Nat) : (a ^ n) % r = 1 % r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ]; exact mulOne ih ha

theorem partOne (r q X Y : Nat) : (1 + X * r + Y * r ^ (q+1)) % r = 1 % r := by
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]

theorem bandOne (r tag count : Nat) (f : Nat → Nat) (hf : ∀ a, f a % r = 1 % r) :
    band tag count f % r = 1 % r := by
  simp only [band]
  exact mulOne (powOne (hf 1) _) (mulOne (powOne (hf 2) _) (powOne (hf 4) _))

theorem massOne (D num q k x y z b t r : Nat) :
    mass D num q k x y z b t r (r^(q+1)) % r = 1 % r := by
  simp only [mass]
  exact mulOne (mulOne (bandOne r _ _ _ fun a => partOne r q _ _)
    (bandOne r _ _ _ fun a => partOne r q _ _)) (powOne (partOne r q num num) _)

theorem powPos {a : Nat} (h : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih h

theorem partPos (X Y E L : Nat) : 0 < 1 + X * E + Y * L :=
  Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right_of_le (Nat.le_add_right 1 _))

theorem bandPos (tag count : Nat) (f : Nat → Nat) (hf : ∀ a, 0 < f a) : 0 < band tag count f := by
  simp only [band]
  exact Nat.mul_pos (powPos (hf 1) _) (Nat.mul_pos (powPos (hf 2) _) (powPos (hf 4) _))

theorem massPos (D num q k x y z b t E L : Nat) : 0 < mass D num q k x y z b t E L := by
  simp only [mass]
  exact Nat.mul_pos (Nat.mul_pos (bandPos _ _ _ fun a => partPos _ _ _ _)
    (bandPos _ _ _ fun a => partPos _ _ _ _)) (powPos (partPos num num E L) _)

theorem word_zero (D num q k x y z b t : Nat) : word D num q k x y z b t 0 = 1 := by
  have hr : 1 < base D num q k x y z b t := by
    unfold base
    have := massPos D num q k x y z b t 1 1
    omega
  have hm := massOne D num q k x y z b t (base D num q k x y z b t)
  simp only [word, Nat.pow_zero, Nat.div_one]
  rw [hm, Nat.mod_eq_of_lt hr]

#print axioms word_zero
end JoinedAge.Gate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
namespace FitMenu

theorem arrival_zero (u b q : ℕ) (w : Window) : arrival u b q w 0 0 = 1 := by
  simp only [arrival, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  exact JoinedAge.Gate.word_zero _ _ _ _ _ _ _ _ _

theorem checkArrivalTable_zero (u b q : ℕ) (w : Window) (data : ℕ → ℕ → ℕ)
    (h : q - w.k - w.x = 0) : checkArrivalTable u b q w data = (data 0 0 == 1) := by
  simp [checkArrivalTable, h, arrival_zero]

#print axioms arrival_zero
#print axioms checkArrivalTable_zero
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
