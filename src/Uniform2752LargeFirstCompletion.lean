import Uniform2752LargeFirstUnusedBits
import Uniform2752RetainedContact

/-! RetainedContact2752 §2. The target bits stay fixed. Resample
the unused suffix of every draw, including entering draws, and
the unused prefix of every arrival. The divergent bit is read. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
open Retained
noncomputable section
set_option autoImplicit false

theorem diff_cut {b v : Retained.Bits} {a d : ℕ} (h : Cut b v a d) :
    firstDiff a 4 0 (relative b v) = d := by
  refine diff_spec _ _ _ _ _ (Nat.zero_le _) (by simpa using h.2.1) h.1 ?_
  intro i hi le
  simp only [Nat.zero_add, relative_bit] at hi le ⊢
  exact ⟨fun ne => le.antisymm (le_of_not_gt fun lt => ne (h.2.2.1 i hi lt)),h.2.2.2 i⟩

def readEnd (b : Retained.Bits) (a : Fin 5) (v : Retained.Bits) :=
  firstDiff a.val 4 0 (relative b v)

theorem readEnd_cut (b : Retained.Bits) (a : Fin 5) (v : Retained.Bits) :
    Cut b v a.val (readEnd b a v) := by
  obtain ⟨d,h⟩ := cut_exists b v a.val (by omega)
  unfold readEnd
  rw [diff_cut h]
  exact h

variable {n : ℕ}

def completeDraw (b : Retained.Bits) (a : Fin 5) (u : Retained.Bits) (x : Draw n) : Draw n :=
  (x.1,flip (readSet a.val (readEnd b a x.2)) u x.2)

theorem complete_end (b : Retained.Bits) (a : Fin 5) (u : Retained.Bits) (x : Draw n) :
    readEnd b a (completeDraw b a u x).2 = readEnd b a x.2 :=
  diff_cut (flip_cut (readEnd_cut b a x.2) u)

theorem complete_twice (b : Retained.Bits) (a : Fin 5) (u : Retained.Bits) (x : Draw n) :
    completeDraw b a u (completeDraw b a u x) = x := by
  refine Prod.ext rfl ?_
  change flip (readSet a.val (readEnd b a (completeDraw b a u x).2)) u _ = x.2
  rw [complete_end]
  exact flip_twice _ u x.2

theorem complete_read (ys : Fin n → Digits) (t : Digits) (b : Retained.Bits)
    (a : Fin 5) (u : Retained.Bits) (x : Draw n) :
    readDraw ys t b a (completeDraw b a u x) = readDraw ys t b a x :=
  congrArg (lookupRun a.val t (ys x.1)) (complete_end b a u x)

def completeForced (b : Retained.Bits) (f : Option (Fin 4)) (u : Retained.Bits)
    (x : Fin (must f) → Draw n) := fun i => completeDraw b (f.getD 0).succ u (x i)

theorem complete_forced (ys : Fin n → Digits) (t : Digits) (b : Retained.Bits)
    (f : Option (Fin 4)) (u : Retained.Bits) (x : Fin (must f) → Draw n) :
    forcedRead ys t b f (completeForced b f u x) = forcedRead ys t b f x := by
  cases f with
  | none => rfl
  | some i => simp only [forcedRead,completeForced,Option.getD_some,complete_read]

variable {S : Miss} {f : Option (Fin 4)} {c m : ℕ}

abbrev Fill (c m : ℕ) := (Fin c → Retained.Bits) × (Fin m → Retained.Bits) × Retained.Bits

def completeSamples (b : Retained.Bits) (u : Fill c m) (x : Samples n S f c m) :
    Samples n S f c m :=
  (fun j => completeDraw b 0 (u.1 j) (x.1 j),
   fun j => ((x.2.1 j).1,completeDraw b (x.2.1 j).1.val.succ (u.2.1 j) (x.2.1 j).2),
   completeForced b f u.2.2 x.2.2)

theorem complete_invol (b : Retained.Bits) (u : Fill c m) (x : Samples n S f c m) :
    completeSamples b u (completeSamples b u x) = x := by
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => Prod.ext rfl ?_)
    (funext fun j => ?_))
  · exact complete_twice _ _ _ _
  · exact complete_twice _ _ _ _
  · exact complete_twice _ _ _ _

theorem eval_complete (ys : Fin n → Digits) (t : Digits) (b : Retained.Bits)
    (u : Fill c m) (x : Samples n S f c m) :
    evaluate ys t b S f (completeSamples b u x) = evaluate ys t b S f x := by
  let g := fun _ : Fin c => readDraw ys t b 0
  let h := fun _ : Fin m => readArr ys t b S
  have left : readRuns g (completeSamples b u x).1 = readRuns g x.1 :=
    read_congr _ _ _ _ fun j => complete_read ys t b 0 (u.1 j) (x.1 j)
  have right : readRuns h (completeSamples b u x).2.1 = readRuns h x.2.1 :=
    read_congr _ _ _ _ fun j =>
      complete_read ys t b (x.2.1 j).1.val.succ (u.2.1 j) (x.2.1 j).2
  unfold evaluate
  unfold g at left
  unfold h at right
  rw [left,right]
  simp only [completeSamples,complete_forced]

#print axioms diff_cut
#print axioms readEnd_cut
#print axioms complete_end
#print axioms complete_twice
#print axioms complete_read
#print axioms complete_forced
#print axioms complete_invol
#print axioms eval_complete
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
