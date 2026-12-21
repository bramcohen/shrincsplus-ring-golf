import Uniform2754HighSourceOrderedEventOrdEarlyScan
import Uniform2754HighSourceOrderedEventOrdEarlyFactors

/-! Entrywise upward rounding in the left-to-right product of
three-state transition matrices. -/
namespace Uniform2754.EarlyReplay.Scan
open Table Finset

abbrev Counts := State → State → ℕ

def eye (s : ℕ) : Counts := fun i j => if i = j then s else 0

def mm (s : ℕ) (v w : Counts) : Counts :=
  fun i j => ∑ k, rounded s (v i k) (w k j)

def scaled (s : ℕ) (m : Matrix) (v : Counts) :=
  ∀ i j, m i j * s ≤ (v i j : ℝ)

theorem mul_upper {s a b : ℕ} {x y : ℝ} (hs : 0 < s)
    (hy : 0 ≤ y) (ha : x * s ≤ (a : ℝ)) (hb : y * s ≤ (b : ℝ)) :
    x * y * s ≤ (rounded s a b : ℝ) := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < s by positivity)
  calc
    _ = (x * s) * (y * s) := by ring
    _ ≤ (a : ℝ) * b := mul_le_mul ha hb (by positivity) (by positivity)
    _ ≤ _ := by exact_mod_cast rounded_upper hs a b

theorem single_product {X : Type} (K : X → Matrix) (x : X) (i j : State) :
    product K [x] i j = K x i j := by simp [product]

variable {X : Type} {s : ℕ} {K : X → Matrix} {M : X → Counts}

theorem extend_scaled (hs : 0 < s) (hn : ∀ x i j, 0 ≤ K x i j)
    {xs : List X} {v : Counts} (hv : scaled s (product K xs) v)
    (x : X) (w : Counts) (hw : scaled s (K x) w) :
    scaled s (product K (xs ++ [x])) (mm s v w) := by
  intro i j
  rw [append,sum_mul,mm,Nat.cast_sum]
  refine sum_le_sum fun k _ => ?_
  rw [single_product]
  exact mul_upper hs (hn _ _ _) (hv _ _) (hw _ _)

theorem accumulate (hs : 0 < s) (hn : ∀ x i j, 0 ≤ K x i j)
    (l : List X) (hm : ∀ x ∈ l, scaled s (K x) (M x))
    (xs : List X) (v : Counts) (hv : scaled s (product K xs) v) :
    scaled s (product K (xs ++ l)) (l.foldl (fun a x => mm s a (M x)) v) := by
  induction l generalizing xs v with
  | nil => simpa using hv
  | cons x l ih =>
    have h := extend_scaled hs hn hv x _ (hm x (List.mem_cons_self ..))
    simpa using ih (fun y hy => hm y (List.mem_cons_of_mem _ hy)) _ _ h

theorem fold_scaled (hs : 0 < s) (hn : ∀ x i j, 0 ≤ K x i j)
    (l : List X) (hm : ∀ x ∈ l, scaled s (K x) (M x)) :
    scaled s (product K l) (l.foldl (fun a x => mm s a (M x)) (eye s)) := by
  have he : scaled s (product K []) (eye s) := by
    intro i j
    by_cases h : i = j <;> simp [eye,product,h]
  exact accumulate hs hn l hm [] _ he

#print axioms fold_scaled
end Uniform2754.EarlyReplay.Scan
