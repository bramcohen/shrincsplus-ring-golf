import Alias29SaturateNat
import Mathlib.Tactic.IntervalCases
namespace Short2755.Primary.RootGame.Alias29.Saturate
open Finset
set_option maxHeartbeats 2400000
structure Five where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
def read (t : Five) : ℕ → ℕ
  | 0 => t.a
  | 1 => t.b
  | 2 => t.c
  | 3 => t.d
  | _ => t.e
def bump (a x y : ℕ) := (2048-a)*x+a*y
def push (p : ℕ) (t : Five) : Five :=
  ⟨bump p t.a t.b,bump p t.b t.c,bump p t.c t.d,bump p t.d t.e,bump p t.e t.e⟩
def batch (f : ℕ → ℕ) (l : List ℕ) := l.foldr push ⟨f 0,f 1,f 2,f 3,f 4⟩
theorem agrees (f : ℕ → ℕ) (l : List ℕ) (i : ℕ) (hi : i ≤ 4) :
    read (batch f l) i = numer f l i := by
  induction l generalizing i with
  | nil => interval_cases i <;> rfl
  | cons a l ih =>
    rw [numer,← ih i hi,← ih _ (min_le_left _ _)]
    interval_cases i <;> rfl

def eval (f : ℕ → ℕ) (l z h : ℕ) := (batch f (tickets l z h)).a

theorem eval_price {H : Type} [DecidableEq H] [Fintype H] (p : H → ℚ) (l z h : ℕ)
    (hh : h ≤ z) (hp : (univ.toList.map p).Perm ((tickets l z h).map prob))
    (g : ℕ → ℚ) (f : ℕ → ℕ) (D : ℕ) (hd : 0 < D) (he : ∀ i ≤ 4, g i = (f i:ℚ)/D) :
    (∑ s ∈ (univ : Finset H).powerset, ((∏ j ∈ s, p j) * (∏ j ∈ univ \ s, (1-p j))) *
      g (min 4 s.card)) = (eval f l z h:ℚ) / (D * 2048^(l+z)) := by
  have e : eval f l z h = numer f (tickets l z h) 0 := agrees f _ 0 (by decide)
  rw [e,← price p l z h hh hp f D hd]
  refine sum_congr rfl fun s _ => ?_
  rw [he _ (min_le_left _ _)]
  rfl
#print axioms eval_price
end Short2755.Primary.RootGame.Alias29.Saturate
