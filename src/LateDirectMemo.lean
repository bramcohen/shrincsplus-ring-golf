import LateDirectCheck
import LateDirectFamilies

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric
open _root_.Uniform2754.LateProduct _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option exponentiation.threshold 1024

namespace Reuse

def arg (x : ℕ) (f : ℕ → ℕ) :=
  match x with
  | 0 => f 0
  | j+1 => f (j+1)

theorem arg_eq (x : ℕ) (f : ℕ → ℕ) : arg x f = f x := by cases x <;> rfl

def extract (u b k e l : ℕ) (i o : Bool) (a s : ℕ) :=
  let z := Box.family u b e l i o a
  let g := (z >>> (15776*k)) &&& (2^15776-1)
  (g >>> (544*s)) &&& (2^544-1)

theorem extract_eq (u b k e l : ℕ) (i o : Bool) (a s : ℕ) :
    extract u b k e l i o a s = Direct.rate u b k e l i o a s := by
  simp only [extract, Box.family_eq, Direct.rate, Fold.R, Raw.readRate, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, ← Nat.pow_mul, show 544*29=15776 by decide]

def product (u b k e l : ℕ) (i : Bool) (G : Gain) :=
  total (fun s =>
    let pair := fun a => times (extract u b k e l i true a s) (G true a s) +
      times (extract u b k e l i false a s) (G false a s)
    pair 0 + (pair 1 + pair 2)) (k+e+l+1)

theorem product_eq (u b k e l : ℕ) (i : Bool) (G : Gain) :
    product u b k e l i G = dot u b k e l i G := by
  simp only [product, extract_eq, dot]

def gain (Q : Page) (j d y z ty tz : ℕ) : Gain := fun o a s =>
  if 10 < s then Q.pool o s else
    arg s fun k => arg (j-s) fun x => arg (Badges.raise a) fun tx =>
      Q.fine o d ⟨k,x,y,z,tx,ty,tz⟩

theorem gain_eq (n b : ℕ) (Q : Page) (age : ℕ) (w : Window) (j : ℕ) :
    let d := depth b age w j
    let v := shift n age w j 0 0 d
    gain Q j d v.y v.z v.ty v.tz = next n b Q age w j := by
  intro d v
  funext o a s
  simp only [gain, arg_eq, next, v, d, shift, move]
  split_ifs <;> rfl

def column (u b n : ℕ) (Q : Page) (i : Bool) (age : ℕ) (w : Window) (e l : ℕ) :=
  let j := w.k+(e+l)
  let d := depth b age w j
  let v := shift n age w j 0 0 d
  arg w.k fun k => arg e fun r => arg l fun t => arg d fun p =>
  arg v.y fun y => arg v.z fun z => arg v.ty fun ty => arg v.tz fun tz =>
    product u b k r t i (gain Q (k+(r+t)) p y z ty tz)

theorem column_eq (u b n : ℕ) (Q : Page) (i : Bool) (age : ℕ) (w : Window) (e l : ℕ) :
    column u b n Q i age w e l =
      dot u b w.k e l i (next n b Q age w (w.k+(e+l))) := by
  simp only [column, arg_eq, product_eq, gain_eq]

def fine (u b n : ℕ) (Q : Page) (i : Bool) (age : ℕ) (w : Window) :=
  triangle u b n w.k (rates u b n age w) (cut b n w.k) (column u b n Q i age w)

theorem fine_eq (u b n : ℕ) (Q : Page) (i : Bool) (age : ℕ) (w : Window) :
    fine u b n Q i age w = detail u b n Q i age w := by
  unfold fine detail
  exact congrArg (triangle u b n w.k (rates u b n age w) (cut b n w.k))
    (funext fun e => funext fun l => column_eq u b n Q i age w e l)

def pool (u b n : ℕ) (Q : Page) (i : Bool) (k c : ℕ) :=
  if n < c then 0 else
  triangle u b n k (Packed.pool u b n k (n-k)) (n+1) (fun e l =>
    if e+l < c then 0 else
      arg e fun r => arg l fun t => product u b k r t i (fun o _ s => Q.pool o s))

theorem pool_eq (u b n : ℕ) (Q : Page) (i : Bool) (k c : ℕ) :
    pool u b n Q i k c = tail u b n Q i k c := by
  simp only [pool, arg_eq, product_eq, tail]

def advancePage (u b n : ℕ) (I Q : Page) : Page where
  fine i age w := roundUp n (I.fine i age w + (if b = 10 then 0 else
    Packed.upward (fine u b n Q i age w +
      arg w.k (fun k => pool u b n Q i k (cut b n k))) (Packed.scale u b n 1)) + 12)
  pool i k := roundUp n (I.pool i k + (if b = 10 then 0 else
    Packed.upward (pool u b n Q i k 0) (Packed.scale u b n 1)) + 12)

theorem advancePage_eq (u b n : ℕ) (I Q : Page) :
    advancePage u b n I Q = step u b n I Q := by
  simp only [advancePage, arg_eq, fine_eq, pool_eq, step]

def pages (u n : ℕ) (I : ℕ → Page) : ℕ → Page
  | 0 => zero
  | d+1 =>
    let b := 10-d
    advancePage (sharedWidth u b) b n (I b) (pages u n I d)

theorem pages_eq (u n : ℕ) (I : ℕ → Page) (d : ℕ) : pages u n I d = columns u n I d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [pages, columns, ih, advancePage_eq]

def value (u n : ℕ) (I : ℕ → Page) :=
  total (fun k => n.choose k * (u-1)^(n-k) * (pages u n I 11).fine false 3 (origin k)) (n+1)

theorem value_eq (u n : ℕ) (I : ℕ → Page) : value u n I = opening u n I := by
  rw [value, opening, pages_eq]

end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric
