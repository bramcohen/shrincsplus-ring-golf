import Uniform2754RimArithmeticDefReduced
import Uniform2754RimArithmeticDefTwoCore
import Uniform2754RimArithmeticScaleConvolve
import Uniform2754RimArithmeticStream
import Uniform2754RimArithmeticScaleFront
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
open Pool
set_option maxHeartbeats 800000

structure Record where
  p : Pattern
  n : ℕ
  values : List ℕ

def Record.get (r : Record) (c f : ℕ) := r.values[c*(r.n+1)+f]?.getD 0

def test (L : List RankAtom) (r : Record) :=
  (List.range (r.n+1)).all fun c => (List.range (r.n+1-c)).all fun f =>
    decide (r.get c f = eval L r.n c f)

def Good (r : Record) := ∀ c f, c+f ≤ r.n → r.get c f = eval (fastRanks r.p) r.n c f

theorem sound {r : Record} {L : List RankAtom} (e : L = fastRanks r.p)
    (h : test L r = true) : Good r := by
  subst L
  intro c f hc
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h c (List.mem_range.mpr (by omega))) f (List.mem_range.mpr (by omega)))

abbrev Book := ℕ → {r : Record // Good r}

inductive BTree (α : Type) where
  | f (a : α)
  | p (k : ℕ) (a b : α)
  | n (k : ℕ) (l r : BTree α)

def BTree.get {α : Type} : BTree α → ℕ → α
  | .f a, _ => a
  | .p k a b, x => if x < k then a else b
  | .n k l r, x => if x < k then l.get x else r.get x

def getK (B : Book) (p : Pattern) (c f i : ℕ) : ℕ :=
  let r := (B (rankTwoKey p)).val
  if p.length = 4 ∧ p = r.p ∧ c+f ≤ r.n then
    32400^(78-c-f) * ((r.get c f >>> (width r.n * i)) &&& (2^width r.n - 1))
  else kernel p c f i

theorem getK_eq (B : Book) (p : Pattern) (c f i : ℕ) :
    getK B p c f i = kernel p c f i := by
  unfold getK
  generalize e : rankTwoKey p = k
  dsimp only
  split
  · next h =>
    rw [kernel_eq p (fastRanks p) _ c f i h.1 rfl h.2.2,
      (B k).property c f h.2.2,← h.2.1,Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow,pow_mul]
  · rfl

def sumFold {α : Type} (xs : List α) (g : α → ℤ) :=
  List.rec (motive := fun _ => ℤ) 0 (fun a _ t => g a + t) xs

theorem sumFold_eq {α : Type} (xs : List α) (g : α → ℤ) :
    sumFold xs g = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,List.sum_cons,← ih]; rfl

def norm (n : ℕ) (g : ℕ → ℤ) :=
  Nat.rec (motive := fun _ => ℤ) 0 (fun k _ => g k) (n+1)
theorem norm_eq (n : ℕ) (g : ℕ → ℤ) : norm n g = g n := rfl

def cont (A : ℕ) (T : Moments) (D : Hist ℕ) (L : Hist (Cut × ℕ)) (i b : ℕ) :=
  sumFold (grouped L) fun t => sumFold (List.range (b+1)) fun j =>
    let m := norm (b-j) (costConvolution A D t.2)
    if m = 0 then 0 else (b.choose j : ℤ) * m * T t.1 i j

theorem cont_eq (A : ℕ) (T : Moments) (D : Hist ℕ) (L : Hist (Cut × ℕ)) (i b : ℕ) :
    cont A T D L i b = combined A T D L i b := by
  rw [← fastCombined_eq]
  simp only [cont,sumFold_eq,norm_eq,fastCombined]
  rfl

def piece (B : Book) (p : Pattern) (c f : ℕ) (q : ℕ → ℤ) : ℤ :=
  sumFold (List.range (c+f+1)) fun i =>
    if q i = 0 then 0 else (getK B p c f i : ℤ) * q i

private theorem mulZero (x y : ℤ) : (if y = 0 then 0 else x*y) = x*y := by
  split <;> simp_all

theorem piece_eq (B : Book) (p : Pattern) (c f : ℕ) (q : ℕ → ℤ) :
    piece B p c f q = skipDot p c f q := by
  rw [skipDot_eq,dot_eq]
  simp only [piece,sumFold_eq,mulZero,getK_eq]

def productJob (B : Book) (A : ℕ) (T : Moments) (c h : ℕ) (j : Job) : ℤ :=
  sumFold (List.range (h+1)) fun f => (h.choose f:ℤ) *
    norm (h-f) fun b => piece B j.p c f (fun i => cont A T j.before j.after i b)

theorem productJob_eq (B : Book) (A : ℕ) (T : Moments) (c h : ℕ) :
    productJob B A T c h = work A T c h := by
  funext j
  simp only [productJob,sumFold_eq,norm_eq,cont_eq,piece_eq,work]

#print axioms productJob_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
