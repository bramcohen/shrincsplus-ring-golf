import Uniform2752LargeFirstSamples

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Rank

theorem diff_suffix (r n s : ℕ) (w v : Fin n → Bool)
    (eq : ∀ i, r ≤ s+i.val → w i = v i) :
    firstDiff r n s w = firstDiff r n s v := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have step := ih (s+1) (fun i => w i.succ) (fun i => v i.succ)
      (fun i hi => eq i.succ (by change r ≤ s+(i.val+1); omega))
    rw [firstDiff,firstDiff,step]
    by_cases h : r ≤ s
    · rw [eq 0 (by simpa using h)]
    simp [h]

variable {n : ℕ}

def padDraw (r : Fin 5) (u : Fin 4 → Bool) (d : Draw n) : Draw n :=
  (d.1,fun i => if i.val < r.val then xor (u i) (d.2 i) else d.2 i)

theorem pad_twice (r : Fin 5) (u : Fin 4 → Bool) (d : Draw n) :
    padDraw r u (padDraw r u d) = d := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [padDraw]
  split
  · cases u i <;> cases d.2 i <;> rfl
  rfl

theorem pad_read (ys : Fin n → Digits) (t : Digits) (b : Fin 4 → Bool)
    (r : Fin 5) (u : Fin 4 → Bool) (d : Draw n) :
    readDraw ys t b r (padDraw r u d) = readDraw ys t b r d := by
  unfold readDraw readOne
  apply congrArg (lookupRun r.val t (ys d.1))
  apply diff_suffix
  intro i hi
  change xor (b i) (if i.val < r.val then xor (u i) (d.2 i) else d.2 i) = xor (b i) (d.2 i)
  rw [if_neg (by omega)]

def padForced (f : Option (Fin 4)) (u : Fin 4 → Bool)
    (d : Fin (must f) → Draw n) : Fin (must f) → Draw n :=
  fun i => padDraw ((f.getD 0).succ) u (d i)

theorem forced_pad (ys : Fin n → Digits) (t : Digits) (b : Fin 4 → Bool)
    (f : Option (Fin 4)) (u : Fin 4 → Bool) (d : Fin (must f) → Draw n) :
    forcedRead ys t b f (padForced f u d) = forcedRead ys t b f d := by
  cases f with
  | none => rfl
  | some l =>
    simp only [forcedRead,padForced,Option.getD_some,pad_read]

variable {S : Miss} {f : Option (Fin 4)} {c m : ℕ}

def padSamples (u : Fin m → Fin 4 → Bool) (v : Fin 4 → Bool)
    (x : Samples n S f c m) : Samples n S f c m :=
  (x.1,fun j => ((x.2.1 j).1,padDraw (x.2.1 j).1.val.succ (u j) (x.2.1 j).2),
    padForced f v x.2.2)

theorem samples_twice (u : Fin m → Fin 4 → Bool) (v : Fin 4 → Bool)
    (x : Samples n S f c m) : padSamples u v (padSamples u v x) = x := by
  refine Prod.ext rfl (Prod.ext (funext fun j => Prod.ext rfl ?_) (funext fun j => ?_))
  · exact pad_twice _ _ _
  · exact pad_twice _ _ _

theorem eval_pad (ys : Fin n → Digits) (t : Digits) (b : Fin 4 → Bool)
    (u : Fin m → Fin 4 → Bool) (v : Fin 4 → Bool) (x : Samples n S f c m) :
    evaluate ys t b S f (padSamples u v x) = evaluate ys t b S f x := by
  let g := fun _ : Fin m => readArr ys t b S
  have eq : readRuns g (padSamples u v x).2.1 = readRuns g x.2.1 :=
    read_congr _ _ _ _ fun j => pad_read ys t b (x.2.1 j).1.val.succ (u j) (x.2.1 j).2
  unfold evaluate
  unfold g at eq
  rw [eq]
  simp only [padSamples,forced_pad]

end Rank
#print axioms Rank.diff_suffix
#print axioms Rank.samples_twice
#print axioms Rank.eval_pad
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
