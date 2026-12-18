import Uniform2754RimArithmeticScaleAdaptiveShift
import Uniform2754RimArithmeticScaleSlots

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
open Pool
set_option maxHeartbeats 2000000

abbrev Shift := Pattern → Cut → Pattern → ℤ
abbrev Plan := Pattern → ℕ → ℕ → Fin 5

/-- Fix the prefix pattern, midpoint and prefix cost histogram. The contracted
suffix in the final argument of reconstruct is independent of the prefix costs. -/
def inner (K : Rank) (c h : ℕ) (T : Moments) (A : ℤ) (B : Shift)
    (p : Pattern) (v : Cut) (D : Hist ℕ) (R : Hist Row) :=
  ((grouped R).map fun q =>
    reconstruct D (A-B p v q.1) (piece K (p++q.1) c (message q.2 (B p v q.1) T)) h).sum

theorem inner_eq (K : Rank) (c h : ℕ) (T : Moments) (A : ℤ) (B : Shift)
    (p : Pattern) (v : Cut) (D : Hist ℕ) (R : Hist Row) :
    inner K c h T A B p v D R = eval D (fun d => eval R (fun z =>
      row K (p++z.1) c (T z.2.1) (A-((d+z.2.2:ℕ):ℤ)) h)) := by
  have e (d : ℕ) := grouped_sum (α:=Pattern) (β:=Cut × ℕ) R
    (fun q z => row K (p++q) c (T z.1) (A-((d+z.2:ℕ):ℤ)) h)
  simp only [inner,reconstruct_eq,← e,eval_map_sum]

def split (K : Rank) (c h : ℕ) (T : Moments) (A : ℤ) (B : Shift)
    (L : Hist Row) (R : Cut → Hist Row) :=
  ((grouped L).map fun p => ((grouped p.2).map fun v =>
    inner K c h T A B p.1 v.1 v.2 (R v.1)).sum).sum

theorem split_eq (K : Rank) (c h : ℕ) (T : Moments) (A : ℤ) (B : Shift)
    (hs ts : List ℕ) (u : Cut) :
    split K c h T A B (rows hs u) (rows ts) =
    runSlots (hs++ts) u (fun p v d => row K p c (T v) (A-d) h) := by
  rw [run_halves hs ts]
  let g := fun p v d => eval (rows ts v) (fun z =>
    row K (p++z.1) c (T z.2.1) (A-((d+z.2.2:ℕ):ℤ)) h)
  have e (p : Pattern) (L : Hist (Cut × ℕ)) :=
    grouped_sum (α:=Cut) (β:=ℕ) L (g p)
  have f := grouped_sum (α:=Pattern) (β:=Cut × ℕ) (rows hs u)
    (fun p v => g p v.1 v.2)
  unfold g at e f
  simp only [split,inner_eq,e,f,halves]

def select (K : Rank) (depth : Plan) (d : ℕ) : Rank :=
  fun p c f i => if (depth p c f).val = d then K p c f i else 0

private theorem sum_select (K : Rank) (depth : Plan) (p : Pattern) (c f i : ℕ) :
    ((List.range 5).map fun d => select K depth d p c f i).sum = K p c f i := by
  simp [select,list_finite,Finset.mem_range]

private theorem commute {α β : Type} (L : List α) (M : List β) (g : α → β → ℤ) :
    (L.map fun i => (M.map (g i)).sum).sum = (M.map fun j => (L.map fun i => g i j).sum).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    clear ih
    induction M with
    | nil => simp
    | cons j M ih =>
      simp only [List.map_cons,List.sum_cons] at *
      rw [← ih]
      ring

private theorem distribute {α : Type} (L : List α) (a b : ℤ) (g : α → ℤ) :
    (L.map fun i => a * (g i * b)).sum = a * ((L.map g).sum * b) := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.map_cons,List.sum_cons,ih,add_mul,mul_add]

private theorem push {α : Type} (L : List α) (a : ℤ) (g : α → ℤ) :
    a * (L.map g).sum = (L.map fun i => a * g i).sum := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

theorem piece_select (K : Rank) (depth : Plan) (p : Pattern) (c : ℕ) (q : ℕ → Seq) (h : ℕ) :
    ((List.range 5).map fun d => piece (select K depth d) p c q h).sum = piece K p c q h := by
  unfold piece
  rw [commute]
  apply congrArg List.sum
  apply List.map_congr_left
  intro f _
  simp only [push]
  rw [commute]
  simp only [distribute,sum_select]

def adaptive (n : ℕ) (depth : Plan) (hs : List ℕ) (A : ℕ) (B : ℕ → Shift) (T : Moments) :
    Moments := fun u c h =>
  ((List.range 5).map fun d => split (select (full n) depth d) c h T A (B d)
    (rows (hs.take d) u) (rows (hs.drop d))).sum

theorem adaptive_eq (n : ℕ) (depth : Plan) (hs : List ℕ) (A : ℕ)
    (B : ℕ → Shift) (T : Moments) :
    adaptive n depth hs A B T = Cap.block n hs A T := by
  funext u c h
  simp only [adaptive,split_eq,List.take_append_drop]
  rw [←run_sum hs u (List.range 5)
    (fun d p v k => row (select (full n) depth d) p c (T v) ((A:ℤ)-k) h)]
  have e (p : Pattern) (v : Cut) (k : ℕ) :
      ((List.range 5).map fun d => row (select (full n) depth d) p c (T v) ((A:ℤ)-k) h).sum =
      Cap.contract n A T p v k c h := by
    rw [←row_eq]
    exact piece_select _ _ _ _ _ _
  simp only [e,Cap.block]

#print axioms adaptive_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
