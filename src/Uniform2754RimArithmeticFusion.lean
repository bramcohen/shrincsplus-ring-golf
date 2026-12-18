import Uniform2754RimArithmeticDefReducedAtoms
import Uniform2754RimArithmeticScaleReducedCap
import Uniform2754RimArithmeticEndDot
import Uniform2754RimArithmeticGroup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
set_option maxHeartbeats 1200000

abbrev Seq := ℕ → ℤ
abbrev Data := ℤ × ℕ

/-- The first component is a signed radix evaluation. The second bounds each
coefficient, allowing cancellation without a separate pass over the digits. -/
def rev (B : ℕ) (q : Seq) : ℕ → ℤ
  | 0 => q 0
  | n+1 => rev B q n * B + q (n+1)

def Valid (B n : ℕ) (q : Seq) (x : Data) : Prop :=
  x.1 = rev B q n ∧ ∀ i ≤ n, |q i| ≤ (x.2:ℤ)

def source (B n : ℕ) (q : Seq) : Data := (rev B q n, columnShift q n)

theorem source_ok (B n : ℕ) (q : Seq) : Valid B n q (source B n q) :=
  ⟨rfl,columnShift_bound q n⟩

def plus (x y : Data) : Data := (x.1+y.1,x.2+y.2)
def scale (a : ℤ) (x : Data) : Data := (a*x.1,a.natAbs*x.2)

theorem plus_ok {B n : ℕ} {q r : Seq} {x y : Data} (a : Valid B n q x) (b : Valid B n r y) :
    Valid B n (fun i => q i+r i) (plus x y) := by
  constructor
  · simp only [plus,a.1,b.1]
    clear a b
    induction n with
    | zero => rfl
    | succ n ih => rw [rev,rev,rev,←ih]; ring
  · intro i hi
    simp only [plus,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (a.2 i hi) (b.2 i hi))

theorem scale_ok {B n : ℕ} {q : Seq} {x : Data} (a : ℤ) (hx : Valid B n q x) :
    Valid B n (fun i => a*q i) (scale a x) := by
  constructor
  · simp only [scale,hx.1]
    clear hx
    induction n with
    | zero => rfl
    | succ n ih => rw [rev,rev,←ih]; ring
  · intro i hi
    simp only [scale,Nat.cast_mul,Int.natCast_natAbs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hx.2 i hi) (abs_nonneg _)

def total {α : Type} (l : List α) (g : α → Data) :=
  List.rec (motive := fun _ => Data) (0,0) (fun z _ t => plus (g z) t) l

theorem total_ok {α : Type} {B n : ℕ} (l : List α) (g : α → Data) (q : α → Seq)
    (e : ∀ z ∈ l, Valid B n (q z) (g z)) :
    Valid B n (fun i => (l.map fun z => q z i).sum) (total l g) := by
  induction l with
  | nil =>
    constructor
    · simp only [List.map_nil,List.sum_nil]
      clear e
      induction n with
      | zero => rfl
      | succ n ih => rw [rev,← ih]; simp [total]
    · simp [total]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact plus_ok (e _ (by simp)) (ih fun z hz => e _ (by simp [hz]))

abbrev Shelf := Cut → ℕ → Data
abbrev Rows := List (Cut × Pool.Hist ℕ)

def weights (A : ℕ) (R : Rows) (b : ℕ) (P : Shelf) :=
  total R fun t => total (List.range (b+1)) fun j =>
    scale ((b.choose j:ℤ) * Pool.costMoment A t.2 (b-j)) (P t.1 j)

theorem weights_ok {B n : ℕ} (A : ℕ) (L : Pool.Hist (Cut × ℕ)) (b : ℕ)
    (P : Shelf) (T : Moments) (ok : ∀ v j, j ≤ b → Valid B n (fun i => T v i j) (P v j)) :
    Valid B n (fun i => Pool.merge A T L i b) (weights A (Pool.grouped L) b P) := by
  unfold weights Pool.merge
  apply total_ok
  intro z _
  apply total_ok
  intro j hj
  exact scale_ok _ (ok _ _ (Nat.le_of_lt_succ (List.mem_range.mp hj)))

def unsigned (B n : ℕ) (x : Data) :=
  (x.1 + (x.2:ℤ) * rev B (fun _ => 1) n).toNat

theorem unsigned_eq {B n : ℕ} {q : Seq} {x : Data} (e : Valid B n q x) :
    unsigned B n x = reverseDigits x.2 B q n := by
  have h := e.2
  rw [unsigned,e.1]
  clear e
  suffices rev B q n + (x.2:ℤ) * rev B (fun _ => 1) n = (reverseDigits x.2 B q n:ℤ) by
    rw [this,Int.toNat_natCast]
  induction n with
  | zero => simp only [rev,reverseDigits,Int.toNat_of_nonneg (by have := abs_le.mp (h 0 le_rfl); omega : 0 ≤ q 0 + x.2),mul_one]
  | succ n ih =>
    have hn : 0 ≤ q (n+1) + x.2 := by have := abs_le.mp (h (n+1) le_rfl); omega
    rw [rev,rev,reverseDigits,Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg hn,
        ← ih (fun i hi => h i (by omega))]
    ring

#print axioms weights_ok
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
