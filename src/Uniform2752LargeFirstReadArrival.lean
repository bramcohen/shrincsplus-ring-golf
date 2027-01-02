import Uniform2752LargeFirstReadRun

/-! At a new arrival, the step preceding the central run is itself
prescribed. Only the post-arrival bits appear in the read interval. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
open Finset Contacts Retained
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

def arrivalSite (w : Path) (t : ℕ) :=
  ((w.site t).val + 1024 + (w.dir t).toNat) % 2049

theorem other_parent (p w : Path) (t : ℕ) (off : p.site t ≠ w.site t)
    (on : p.site (t+1) = w.site (t+1)) :
    (p.site t).val = arrivalSite w t ∧ p.dir t = !(w.dir t) := by
  rw [p.follows,w.follows,Fin.ext_iff] at on
  rw [Ne,Fin.ext_iff] at off
  change (2*(p.site t).val+(p.dir t).toNat)%2049 =
    (2*(w.site t).val+(w.dir t).toNat)%2049 at on
  unfold arrivalSite
  have rem (n : ℕ) (h : n < 4098) :
      n%2049 = if n < 2049 then n else n - 2049 := by
    split
    next h => exact Nat.mod_eq_of_lt h
    next h' =>
      rw [Nat.mod_eq_sub_mod (le_of_not_gt h'),Nat.mod_eq_of_lt (by omega : n-2049 < 2049)]
  have small (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have l := small (p.dir t)
  have r := small (w.dir t)
  rw [rem _ (by omega),rem _ (by omega)] at on
  rw [rem _ (by omega)]
  cases a : p.dir t <;> cases b : w.dir t <;>
    simp only [a,b,Bool.toNat_false,Bool.toNat_true,Bool.not_true,Bool.not_false] at on ⊢ <;>
    constructor <;> first | rfl | (split_ifs at on ⊢ <;> omega)

structure Incoming (p w : Path) (s i d : ℕ) : Prop where
  off : ¬ liveAt p w s i
  run : Reading p w s (i+1) d

variable {p w : Path} {s i d : ℕ}

theorem Incoming.start (h : Incoming p w s i d) :
    (p.site (s+i)).val = arrivalSite w (s+i) ∧ p.dir (s+i) = !(w.dir (s+i)) :=
  other_parent p w (s+i) h.off (by rw [Nat.add_assoc]; exact h.run.start)

theorem Incoming.not_before (h : Incoming p w s i d) {j : ℕ} (le : j ≤ i) :
    ¬ liveAt p w s j :=
  fun hj => h.off (persist p w s j i le (h.run.bits.1.trans h.run.bits.2.1) hj h.run.start)

theorem Incoming.directions {p' : Path} (h : Incoming p w s i d) (h' : Incoming p' w s i d)
    (j : ℕ) (lo : s+i ≤ j) (hi : j < s+min 4 (d+1)) :
    p.dir j = p'.dir j := by
  rcases lo.eq_or_lt with rfl|after
  · exact h.start.2.trans h'.start.2.symm
  exact h.run.directions h'.run j (by omega) hi

#print axioms other_parent
#print axioms Incoming.not_before
#print axioms Incoming.directions
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
