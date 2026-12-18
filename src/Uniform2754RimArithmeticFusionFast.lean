import Uniform2754RimArithmeticFusionRun
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

def moment (A : ℕ) (D : Pool.Hist ℕ) (r : ℕ) :=
  List.rec (motive := fun _ => ℤ) 0
    (fun z _ t => z.2 * ((A:ℤ)-z.1)^r + t) D

theorem moment_eq (A : ℕ) (D : Pool.Hist ℕ) (r : ℕ) :
    moment A D r = Pool.costMoment A D r := by
  induction D with
  | nil => rfl
  | cons a l ih =>
    change _ + moment A l r = _
    rw [ih]
    simp only [Pool.costMoment,Pool.eval,List.map_cons,List.sum_cons]

def reduce (m : ℕ) (f : ℕ → Data) :=
  Nat.rec (motive := fun _ => Data) (0,0) (fun i x => plus x (f i)) m

theorem reduce_eq (m : ℕ) (f : ℕ → Data) : reduce m f = total (List.range m) f := by
  have push (xs : List ℕ) (y : ℕ) : total (xs ++ [y]) f = plus (total xs f) (f y) := by
    induction xs with
    | nil => simp [total,plus]
    | cons a xs ih =>
      change plus (f a) (total (xs ++ [y]) f) = plus (plus (f a) (total xs f)) (f y)
      rw [ih]
      simp only [plus,add_assoc]
  induction m with
  | zero => rfl
  | succ k ih =>
    change plus (reduce k f) (f k) = _
    rw [ih,List.range_succ,push]

def quick (A : ℕ) (R : Rows) (P : Shelf) (b : ℕ) :=
  total R fun t => reduce (b+1) fun j =>
    let z := key (b-j) (moment A t.2)
    if z = 0 then (0,0) else scale ((b.choose j:ℤ)*z) (P t.1 j)

theorem quick_eq (A : ℕ) (R : Rows) (P : Shelf) (b : ℕ) :
    quick A R P b = weights A R b P := by
  have skip (z m : ℤ) (x : Data) : (if z = 0 then (0,0) else scale (m*z) x) =
      scale (m*z) x := by
    by_cases e : z = 0 <;> simp [e,scale]
  simp only [quick,reduce_eq,key_eq,moment_eq,skip,weights]

def scan (m : ℕ) (g : ℕ → ℤ) :=
  Nat.rec (motive := fun _ => ℤ) 0 (fun i t => t + g i) m

theorem scan_eq (m : ℕ) (g : ℕ → ℤ) : scan m g = ((List.range m).map g).sum := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change scan k g + g k = _
    simp [ih,List.range_succ]

def calculate (n w : ℕ) (K : ℕ → ℕ → ℕ) (Q : ℕ → Data) (c h : ℕ) :=
  scan (h+1) fun f => (h.choose f:ℤ) *
      key c fun i => key f fun k => key (h-k) fun b => one n w K Q i k b

theorem calculate_eq (n w : ℕ) (K : ℕ → ℕ → ℕ) (A : ℕ) (R : Rows) (P : Shelf) (c h : ℕ) :
    calculate n w K (quick A R P) c h = run n w K (fun b => weights A R b P) c h := by
  have e : quick A R P = fun b => weights A R b P := funext (quick_eq A R P)
  rw [calculate,scan_eq,e]; rfl

#print axioms calculate_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
