import Uniform2754RimArithmeticScaleAdaptivePlain
import Uniform2754RimArithmeticScaleAdaptivePack

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
open Pool
set_option maxHeartbeats 1700000

def mass {α : Type} (L : Hist α) := (L.map fun z => |z.2|).sum

def spike (k : ℕ) : Seq := fun i => if i=k then 1 else 0

def coefficients (L : Hist ℕ) : Seq := fun i => eval L (fun k => spike k i)

theorem magnitude (L : Hist ℕ) (i : ℕ) : |coefficients L i| ≤ mass L := by
  induction L with
  | nil => simp [coefficients,mass,eval_nil]
  | cons z L ih =>
    have e : coefficients (z::L) i = z.2 * spike z.1 i + coefficients L i := eval_cons _ _ _
    rw [e]
    apply le_trans (abs_add_le _ _)
    simp only [mass,List.map_cons,List.sum_cons]
    apply add_le_add _ ih
    unfold spike
    split <;> simp

private theorem lin (B w : ℤ) (a b : Seq) (n : ℕ) :
    code B (fun i => w * a i + b i) n = w * code B a n + code B b n := by
  induction n generalizing a b with
  | zero => simp [code]
  | succ n ih =>
    rw [code,show tail (fun i => w * a i + b i) = fun i => w * tail a i + tail b i by rfl,
      ih,code,code]
    ring

private theorem code_zero (B : ℤ) (n : ℕ) : code B (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [code,show tail (fun _ => 0) = fun _ => 0 by rfl,ih]; ring

private theorem code_spike (B : ℤ) (n k : ℕ) (h : k ≤ n) : code B (spike k) n = B^k := by
  induction n generalizing k with
  | zero => simp [show k=0 by omega,code,spike]
  | succ n ih =>
    cases k with
    | zero =>
      rw [code,show tail (spike 0) = fun _ => 0 by funext i; simp [tail,spike],code_zero]
      simp [spike]
    | succ k =>
      rw [code,show tail (spike (k+1)) = spike k by funext i; simp [tail,spike],ih k (by omega)]
      simp [spike,pow_succ']

theorem inventory (B : ℤ) (L : Hist ℕ) (n : ℕ) (e : ∀ x ∈ L, x.1 ≤ n) :
    code B (coefficients L) n = eval L (fun k => B^k) := by
  induction L with
  | nil =>
    have h : coefficients [] = fun _ => 0 := rfl
    rw [h,code_zero,eval_nil]
  | cons z L ih =>
    have h : coefficients (z::L) = fun i => z.2 * spike z.1 i + coefficients L i :=
      funext (fun i => eval_cons _ _ _)
    rw [h,lin,code_spike _ _ _ (e z (by simp)),ih (fun x hx => e x (by simp [hx])),eval_cons]

private theorem collapse (g : Seq) (n k : ℕ) (h : k ≤ n) :
    ((List.range (n+1)).map fun i => g i * spike k i).sum = g k := by
  simp [spike,list_finite,Finset.mem_range,h]

private theorem recover (L : Hist ℕ) (n : ℕ) (e : ∀ x ∈ L, x.1 ≤ n) (g : Seq) :
    ((List.range (n+1)).map fun i => g i * coefficients L i).sum = eval L g := by
  simp only [coefficients,←eval_left]
  rw [←eval_map_sum L (List.range (n+1)) (fun k i => g i * spike k i)]
  unfold Pool.eval
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  exact congrArg (z.2 * ·) (collapse g n z.1 (e _ hz))

theorem unique_hist (B : ℤ) (n : ℕ) (L R : Hist ℕ)
    (hl : ∀ x ∈ L, x.1 ≤ n) (hr : ∀ x ∈ R, x.1 ≤ n)
    (pos : 0 < B) (bd : mass L + mass R < B)
    (eq : eval L (fun k => B^k) = eval R (fun k => B^k)) (g : Seq) :
    eval L g = eval R g := by
  rw [←inventory B L n hl,←inventory B R n hr] at eq
  have e := decode (coefficients L) (coefficients R) n pos
    (fun i _ => lt_of_le_of_lt (add_le_add (magnitude L i) (magnitude R i)) bd)
    (by rw [eq,sub_self];exact dvd_zero _)
  rw [← recover L n hl g,← recover R n hr g]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [e i (Nat.le_of_lt_succ (List.mem_range.mp hi))]

#print axioms unique_hist
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
