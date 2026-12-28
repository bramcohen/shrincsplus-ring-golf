import LateDirectAtomPoint

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.AffineRows
open Contacts Paths Finset Batch
open _root_.Alias29 _root_.Alias29.CDF RapidRank
open _root_.Uniform2754.LateProduct.Fast.Bank
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

def join (f : ℕ → List Atoms.Atom) : ℕ → List Atoms.Atom
  | 0 => []
  | n+1 => join f n ++ f n

def rows (c : ℕ) (a j neg : Bool) :=
  let p := point c a j neg
  if c = 0 then join (fun x => p x 0 0 (marg1 8 x)) 10
  else if c = 1 then join (fun x => join (fun y => p x y 0 (marg2 8 x y)) 10) 10
  else join (fun x => join (fun y => join (fun z => p x y z (marg3 8 x y z)) 10) 10) 10

def Agrees (D : Atoms.BankData) (c : ℕ) :=
  ∀ a j neg, (a = true → 1 ≤ c) → (j = true → 2 ≤ c) →
    Atoms.list D c a j neg = rows c a j neg

theorem hide_nonneg (f : ℕ → ℤ) (h : ∀ x, 0 ≤ f x) : 0 ≤ hide 8 f := by
  unfold hide
  generalize 10 = n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [FastRows.total]
    exact add_nonneg ih (by split; exact h n; exact le_rfl)

theorem marginal (x y z : ℕ) : 0 ≤ marg3 8 x y z :=
  hide_nonneg _ (fun _ => by unfold weight; positivity)

theorem second (x y : ℕ) : 0 ≤ marg2 8 x y := hide_nonneg _ (marginal x y)

theorem first (x : ℕ) : 0 ≤ marg1 8 x := hide_nonneg _ (second x)

variable {i a j : Bool} {e l R T L : ℕ}

theorem sum (f : ℕ → ℤ) (g : ℕ → List Atoms.Atom) (n : ℕ)
    (h : ∀ x, f x = (value i a j e l R T L (g x) : ℤ)) :
    FastRows.total f n = (value i a j e l R T L (join g n) : ℤ) := by
  induction n with
  | zero => simp [FastRows.total,join,value]
  | succ n ih =>
    rw [FastRows.total,ih,h n,join]
    simp only [value,List.map_append,List.sum_append,mul_add,Nat.cast_add]

theorem short {c : ℕ} (hc : c < 3) (i a j neg : Bool) (e l R T L : ℕ) :
    shortTotal 8 c (fun t => if t then l else e) R T L neg
        ![i,a,j,false] ![a,j,false,false] =
      (value i a j e l R T L (rows c a j neg) : ℤ) := by
  simp only [shortTotal,rows]
  split
  · apply sum
    intro x
    exact at_point hc i a j neg x 0 0 e l R T L _ (first x)
  split
  · apply sum
    intro x
    apply sum
    intro y
    exact at_point hc i a j neg x y 0 e l R T L _ (second x y)
  rw [if_pos (by omega : c = 2)]
  apply sum
  intro x
  apply sum
  intro y
  apply sum
  intro z
  exact at_point hc i a j neg x y z e l R T L _ (marginal x y z)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.AffineRows
