import Uniform2754LightStageTwoGuard

/-! UNTESTED. Congruence of the streamed guard pieces under a cached table. `accumulate_congr_lt` needs agreement only below
the bound. `fold_congr` and `sample_congr` say the fold and sample at a cell read only that cell's own occupancy values, so
a cached occupancy agreeing with a validated stage at those cells gives the same sample. `entries_congr` and `dotProd_congr`
carry agreement of the samples at the arguments the sum visits to the dot, the quantity `cubeGuard` tests. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

theorem accumulate_congr_lt (f g : Nat → Nat) (n : Nat) (h : ∀ j, j < n → f j = g j) :
    accumulate f n = accumulate g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show accumulate f n + f n = accumulate g n + g n
    rw [ih (fun j hj => h j (by omega)), h n (by omega)]

theorem fold_congr (W W' : Occupancy) (q a b R k i g F G : Nat)
    (h : ∀ c C, W k i g c F G C = W' k i g c F G C) :
    Sparse.fold W q a b R k i g F G = Sparse.fold W' q a b R k i g F G := by
  unfold Sparse.fold
  apply Flow.accumulate_congr
  intro c
  apply Flow.accumulate_congr
  intro C
  rw [h c C]

theorem sample_congr (W W' : Occupancy) (q a b k i g F G m : Nat)
    (h : ∀ c C, W k i g c F G C = W' k i g c F G C) :
    Sparse.sample W q a b k i g F G m = Sparse.sample W' q a b k i g F G m := by
  simp only [Sparse.sample, Flow.memo_eq, fold_congr W W' q a b large k i g F G h]

theorem entries_congr (V V' : Samples) (l i g F G n t : Nat)
    (h : ∀ hh, hh ≤ 1 → V (l-n) i (g+t) F (G+hh) (n-t) = V' (l-n) i (g+t) F (G+hh) (n-t)) :
    entries V l i g F G n t = entries V' l i g F G n t := by
  unfold entries
  apply accumulate_congr_lt
  intro hh hlt
  unfold feed
  rw [h hh (by omega)]

theorem dotProd_congr (l : Nat) (W W' A : Sheet) (h : ∀ n t, n ≤ l → t ≤ n → W n t = W' n t) :
    Sparse.dotProd l W A = Sparse.dotProd l W' A := by
  unfold Sparse.dotProd
  apply accumulate_congr_lt
  intro n hn
  apply accumulate_congr_lt
  intro t ht
  rw [h n t (by omega) (by omega)]

#print axioms accumulate_congr_lt
#print axioms sample_congr
#print axioms entries_congr
#print axioms dotProd_congr
end WarmCore.Intake.Light.Stream
