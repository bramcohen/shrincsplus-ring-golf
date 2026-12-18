import Uniform2754RimArithmeticScaleAdaptiveConv
import Uniform2754RimArithmeticScalePair
import Uniform2754RimArithmeticGroup

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
open Pool
set_option maxHeartbeats 1500000

abbrev Rank := Pattern → ℕ → ℕ → ℕ → ℤ
def full (n : ℕ) : Rank := fun p c f i => Cap.kernel n p c f i

def piece (K : Rank) (p : Pattern) (c : ℕ) (q : ℕ → Seq) (h : ℕ) : ℤ :=
  ((List.range (h+1)).map fun f => (h.choose f : ℤ) *
    ((List.range (c+f+1)).map fun i => K p c f i * q i (h-f)).sum).sum

def row (K : Rank) (p : Pattern) (c : ℕ) (T : ℕ → Seq) (B : ℤ) :=
  piece K p c (fun i => conv (T i) (powers B))

theorem row_eq (n A : ℕ) (p : Pattern) (c : ℕ) (T : Moments) (v : Cut) (d h : ℕ) :
    row (full n) p c (T v) ((A : ℤ)-d) h = Cap.contract n A T p v d c h := by
  have e (x y z : ℤ) : x*y*z = x*z*y := by ring
  simp only [row,piece,conv,full,powers,Cap.contract]
  simp only [mul_right_comm (_ : ℤ) (T v _ _) _]

private theorem weighted (x : Seq) (a : ℕ → ℤ) (g : ℕ → Seq) (l : List ℕ) (h : ℕ) :
    (l.map fun i => a i * conv x (g i) h).sum =
    conv x (fun j => (l.map fun i => a i * g i j).sum) h := by
  induction l with
  | nil => simp [conv,list_finite]
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp only [conv,list_finite,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intros
    ring

theorem piece_shift (K : Rank) (p : Pattern) (c : ℕ) (q : ℕ → Seq) (x : Seq) :
    piece K p c (fun i => conv x (q i)) = conv x (piece K p c q) := by
  funext h
  simp only [piece,weighted]
  exact exchange x (fun f j =>
    ((List.range (c+f+1)).map fun i => K p c f i * q i j).sum) h

/-- Translate the cost after contraction. No sign restriction on either shift. -/
theorem contract_shift (K : Rank) (p : Pattern) (c : ℕ) (T : ℕ → Seq) (X B : ℤ) :
    row K p c T (X+B) = conv (powers X) (row K p c T B) := by
  unfold row
  rw [←conv_powers,←piece_shift]
  exact congrArg (piece K p c) (funext fun i => conv_swap _ _ _)

def moments (D : Hist ℕ) (X : ℤ) : Seq := fun r =>
  eval D fun d => (X-d)^r

def message (L : Hist (Cut × ℕ)) (B : ℤ) (T : Moments) (i : ℕ) : Seq :=
  fun h => eval L fun z => conv (T z.1 i) (powers (B-z.2)) h

def reconstruct (D : Hist ℕ) (X : ℤ) (s : Seq) : Seq :=
  conv (moments D X) s

theorem piece_message (K : Rank) (p : Pattern) (c : ℕ)
    (T : Moments) (B : ℤ) (L : Hist (Cut × ℕ)) (h : ℕ) :
    piece K p c (message L B T) h =
    eval L (fun z => row K p c (T z.1) (B-z.2) h) := by
  simp only [piece,message,row,eval_map_sum,eval_left]

theorem reconstruct_eq (K : Rank) (p : Pattern) (c : ℕ) (T : Moments) (A B : ℤ)
    (D : Hist ℕ) (L : Hist (Cut × ℕ)) (h : ℕ) :
    reconstruct D (A-B) (piece K p c (message L B T)) h =
    eval D (fun d => eval L (fun z =>
      row K p c (T z.1) (A-((d+z.2:ℕ):ℤ)) h)) := by
  have e (d e : ℕ) : A-((d+e:ℕ):ℤ) = (A-B-d)+(B-e) := by omega
  simp only [e,contract_shift K p c _ (A-B-_) (B-_)]
  simp only [reconstruct,conv,moments,powers,piece_message,eval_map_sum,eval_right,eval_left]

#print axioms contract_shift
#print axioms reconstruct_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
