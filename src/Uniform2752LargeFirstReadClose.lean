import Uniform2752LargeFirstReadDeparture

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
open Finset Contacts Retained Retained.Prefix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

variable {p w : Path} {s i a d : ℕ}

def adjacent (w : Path) (t z : ℕ) :=
  z = (w.site t).val ∨ z = ((w.site t).val + 1) % 2049 ∨
    z = ((w.site t).val + 2048) % 2049

theorem adjacent_ne {w : Path} {t z b : ℕ}
    (close : adjacent w t z) (lo : 2 ≤ b) (hi : b ≤ 2047)
    (far : z % 2049 = ((w.site t).val+b) % 2049) : False := by
  unfold adjacent at close
  omega

theorem adjacent_step (w : Path) (t : ℕ) :
    adjacent w (t+1) (step (w.site t) (!(w.dir t))).val := by
  unfold adjacent
  rw [w.follows]
  simp only [step]
  cases w.dir t <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_false,Bool.toNat_true] <;>
    omega

theorem Reading.close (r : Reading p w s a d) (t : ℕ)
    (lo : s+a ≤ t) (hi : t ≤ s+min 4 (d+1)) :
    adjacent w t (p.site t).val := by
  by_cases le : t ≤ s+d
  · have on := r.until_end (i := t-s) (by omega) (by omega)
    change p.site (s+(t-s)) = w.site (s+(t-s)) at on
    rw [Nat.add_sub_of_le (by omega : s ≤ t)] at on
    exact Or.inl (congrArg Fin.val on)
  have endAt : t = s + min 4 (d+1) := by omega
  rw [endAt,r.release,releaseSite,if_pos (by omega : d < 4),
    min_eq_right (by omega : d+1 ≤ 4),← Nat.add_assoc]
  exact adjacent_step _ _

theorem Incoming.close (r : Incoming p w s i d) (t : ℕ)
    (lo : s+i < t) (hi : t ≤ s+min 4 (d+1)) :
    adjacent w t (p.site t).val := r.run.close t (by omega) hi

#print axioms adjacent_ne
#print axioms Reading.close
#print axioms Incoming.close
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
