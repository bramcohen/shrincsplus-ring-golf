import Uniform2754RimArithmeticReplay
import Uniform2754RimArithmeticQuadratic

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
set_option maxHeartbeats 1000000

/-- One pattern pair and its two signed cost histograms. -/
structure Job where
  p : Pattern
  before : Hist ℕ
  after : Hist (Cut × ℕ)

def jobs {H : ℕ} (B : Bank H) (K : Bank (H-2)) (u : Cut) : List Job :=
  (grouped (B.val u)).flatMap fun z => (grouped z.2).flatMap fun w =>
    (grouped (K.val w.1)).map fun k => ⟨z.1++k.1,w.2,k.2⟩

private theorem flatten {α β : Type} (L : List α) (f : α → List β) (g : β → ℤ) :
    ((L.flatMap f).map g).sum = (L.map fun x => ((f x).map g).sum).sum := by
  induction L <;> simp_all

def skipDot (p : Pattern) (c f : ℕ) (q : ℕ → ℤ) :=
  if c = 0 ∧ f = 0 then (32400:ℤ)^78 * 2025 * q 0
  else if (List.range (c+f+1)).all (fun i => decide (q i = 0)) then 0
  else dot p c f q

theorem skipDot_eq (p : Pattern) (c f : ℕ) (q : ℕ → ℤ) :
    skipDot p c f q = dot p c f q := by
  unfold skipDot
  split
  · next h =>
    rw [h.1,h.2,dot_eq]
    rw [show List.range (0+0+1) = [0] from rfl,List.map_singleton,List.sum_singleton,Quadratic.k00,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  split
  · next h =>
    rw [dot_eq]
    have e {L : List ℕ} (hl : ∀ i ∈ L, q i = 0) :
        (L.map fun i => (kernel p c f i:ℤ)*q i).sum = 0 := by
      induction L with
      | nil => rfl
      | cons i L ih =>
        rw [List.map_cons,List.sum_cons,hl i (by simp),mul_zero,zero_add]
        exact ih fun j hj => hl j (by simp [hj])
    exact (e (fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi))).symm
  · rfl

def work (A : ℕ) (T : Moments) (c h : ℕ) (j : Job) : ℤ :=
  ((List.range (h+1)).map fun f => (h.choose f : ℤ) *
    skipDot j.p c f (fun i => combined A T j.before j.after i (h-f))).sum

theorem work_eq (A : ℕ) (T : Moments) (c h : ℕ) (j : Job) :
    work A T c h j = packedApplyKernel j.p (combined A T j.before j.after) c h := by
  simp only [work,skipDot_eq,packedApplyKernel]

theorem jobs_eq {H : ℕ} (B : Bank H) (K : Bank (H-2)) (A : ℕ) (T : Moments)
    (u : Cut) (c h : ℕ) :
    ((jobs B K u).map (work A T c h)).sum = replayBlock B K A T u c h := by
  simp only [jobs,flatten,List.map_map,Function.comp_def,work_eq,replayBlock]

/-- Only this interval must reduce in the kernel. Adjacent intervals can
be checked in different processes, then combined by their equalities. -/
def batch {α : Type} (L : List α) (g : α → ℤ) (i n : ℕ) : ℤ :=
  (((L.drop i).take n).map g).sum

theorem batch_add {α : Type} (L : List α) (g : α → ℤ) (i n m : ℕ) :
    batch L g i (n+m) = batch L g i n + batch L g (i+n) m := by
  unfold batch
  rw [← List.drop_drop,← List.sum_append,← List.map_append]
  congr 2
  generalize L.drop i = S
  induction n generalizing S with
  | zero => simp
  | succ n ih =>
    cases S with
    | nil => simp
    | cons a S => simp [Nat.succ_add,ih]

theorem all_batches {H : ℕ} (B : Bank H) (K : Bank (H-2)) (A : ℕ) (T : Moments)
    (u : Cut) (c h n : ℕ) (hn : (jobs B K u).length ≤ n) :
    batch (jobs B K u) (work A T c h) 0 n = block [H,H-1,H-2,H-2-1] A T u c h := by
  rw [batch,List.drop_zero,List.take_of_length_le hn,jobs_eq,replayBlock_eq,joinedPool_eq]

#print axioms all_batches
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
