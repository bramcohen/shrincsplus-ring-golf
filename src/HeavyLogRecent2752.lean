import HeavyPrefixRecords2752
import Uniform2752LargeSweepJoined

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Log
variable {n : ℕ} {L : Type} [Fintype L] [DecidableEq L]

abbrev State (n : ℕ) (L : Type) := Fin n → Option L

def put (i : Fin n) (s : State n L) (l : L) : State n L :=
  fun w => if w = i then some l else s w

def pre (t : ℕ) (f : Fin n → L) : State n L :=
  fun w => if w.val < t then some (f w) else none

theorem pre_step (f : Fin n → L) (i : Fin n) :
    put i (pre i.val f) (f i) = pre (i.val+1) f := by
  funext w
  by_cases e : w = i
  · simp [put,pre,e]
  simp only [put,pre,if_neg e,show w.val < i.val+1 ↔ w.val < i.val by omega]

def prior (i : Fin n) (s : State n L) (l : L) :=
  univ.filter fun w => w < i ∧ s w = some l

def recent (p : Fin n → X) (i : Fin n) (s : State n L) (l : L) :=
  if h : (prior i s l).Nonempty then some (p ((prior i s l).max' h)) else none

variable (p : Fin n → X) (i : Fin n) (s : State n L)

theorem recent_spec (l : L) (x : X) (e : recent p i s l = some x) :
    ∃ w < i, s w = some l ∧ p w = x ∧ ∀ u < i, s u = some l → u ≤ w := by
  unfold recent at e
  split at e
  · rename_i h
    have hw := (mem_filter.mp (max'_mem (prior i s l) h)).2
    exact ⟨_,hw.1,hw.2,Option.some.inj e,fun u hu eq =>
      le_max' _ u (mem_filter.mpr ⟨mem_univ _,hu,eq⟩)⟩
  contradiction

theorem recent_unique (inj : Function.Injective p) : distinct (recent p i s) := by
  intro a b x ha hb
  obtain ⟨u,_,h1,e1,_⟩ := recent_spec p i s a x ha
  obtain ⟨w,_,h2,e2,_⟩ := recent_spec p i s b x hb
  rw [inj (e1.trans e2.symm)] at h1
  exact Option.some.inj (h1.symm.trans h2)
end Log

#print axioms Log.pre_step
#print axioms Log.recent_spec
#print axioms Log.recent_unique
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
