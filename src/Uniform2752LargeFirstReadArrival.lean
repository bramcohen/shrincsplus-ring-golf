import Uniform2752LargeFirstReadSupport
import Uniform2752LargeFirstRuns

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
open Finset Contacts Retained
open scoped Classical
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 950000
set_option maxRecDepth 10000

section
def window (p : Path) (s : ℕ) : Retained.Bits := fun i => p.dir (s+i.val)

structure Reading (p w : Path) (s a d : ℕ) : Prop where
  start : liveAt p w s a
  bits : Cut (window w s) (window p s) a d

variable {p w : Path} {s a d : ℕ}

theorem Reading.until_end (r : Reading p w s a d) {i : ℕ} (ha : a ≤ i) (hi : i ≤ d) :
    liveAt p w s i := by
  induction i,ha using Nat.le_induction with
  | base => exact r.start
  | succ j hj ih =>
    exact (live_step _ _ _ _ (ih (by omega))).mp
      (r.bits.2.2.1 ⟨j,hi.trans r.bits.2.1⟩ hj hi)

theorem Reading.at_site (r : Reading p w s a d) {i : ℕ} (ha : a ≤ i) (hi : i ≤ 4) :
    liveAt p w s i ↔ i ≤ d := by
  refine ⟨?_,r.until_end ha⟩
  intro live
  induction i with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    by_cases h : a ≤ j
    · have prev := persist p w s a j h hi r.start live
      have le := ih h (by omega) prev
      by_contra bad
      exact r.bits.2.2.2 ⟨j,hi⟩ (show j = d by omega)
        ((live_step _ _ _ _ prev).mpr live)
    exact le_trans (show j+1 ≤ a by omega) r.bits.1

def releaseSite (w : Path) (s d : ℕ) :=
  if d < 4 then step (w.site (s+d)) (!(w.dir (s+d))) else w.site (s+4)

theorem Reading.release (r : Reading p w s a d) :
    p.site (s + min 4 (d+1)) = releaseSite w s d := by
  have same : p.site (s+d) = w.site (s+d) := r.until_end r.bits.1 le_rfl
  unfold releaseSite
  split
  next h =>
    have diff : p.dir (s+d) ≠ w.dir (s+d) := r.bits.2.2.2 ⟨d,h⟩ rfl
    have bit : p.dir (s+d) = !(w.dir (s+d)) := by
      cases a : p.dir (s+d) <;> cases b : w.dir (s+d) <;> simp_all
    rw [min_eq_right h,← Nat.add_assoc,p.follows,same,bit]
  next h =>
    have : d = 4 := le_antisymm r.bits.2.1 (le_of_not_gt h)
    subst d
    exact same

theorem Reading.directions {p' : Path} (r : Reading p w s a d) (r' : Reading p' w s a d)
    (i : ℕ) (lo : s+a ≤ i) (hi : i < s+min 4 (d+1)) :
    p.dir i = p'.dir i := by
  let j : Fin 4 := ⟨i-s,by omega⟩
  have mem : j ∈ readSet a d := mem_filter.mpr ⟨mem_univ _,by dsimp [j]; omega,by dsimp [j]; omega⟩
  have left := (cut_iff _ _ r.bits.1 r.bits.2.1).mp r.bits j mem
  have right := (cut_iff _ _ r.bits.1 r.bits.2.1).mp r'.bits j mem
  simpa only [window,j,Nat.add_sub_of_le (show s ≤ i by omega)] using left.trans right.symm
end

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

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
