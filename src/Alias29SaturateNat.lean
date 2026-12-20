import Alias29Saturate
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Rat.Star
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Eq
import Mathlib.Tactic.Positivity.Core
namespace Short2755.Primary.RootGame.Alias29.Saturate
open Finset
set_option maxHeartbeats 2400000
theorem perm (f : ℕ → ℚ) {l r : List ℚ} (h : l.Perm r) : ∀ i, run f l i = run f r i := by
  induction h with
  | nil => intro; rfl
  | cons x _ ih => intro i; rw [run,run,ih,ih]
  | swap x y l => intro i; simp only [run]; ring
  | trans _ _ a b => intro i; exact (a i).trans (b i)
def prob (a : ℕ) : ℚ := a/2048
def numer (f : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [],i => f (min 4 i)
  | a::l,i => (2048-a)*numer f l i + a*numer f l (min 4 (i+1))
theorem exactNat (f : ℕ → ℕ) (D : ℕ) (hd : 0 < D) (l : List ℕ)
    (hl : ∀ a ∈ l, a ≤ 2048) (i : ℕ) :
    run (fun j => (f j:ℚ)/D) (l.map prob) i =
      (numer f l i : ℚ)/(D * 2048^l.length) := by
  induction l generalizing i with
  | nil => simp [run,numer]
  | cons a l ih =>
    have ha := hl a (by simp)
    have h : ∀ z ∈ l, z ≤ 2048 := fun z hz => hl z (by simp [hz])
    rw [List.map_cons,run,ih h,ih h,numer,List.length_cons,pow_succ,Nat.cast_add,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_sub ha]
    unfold prob
    push_cast
    field_simp
def tickets (l z h : ℕ) := List.replicate l 6 ++ List.replicate (z-h) 24 ++ List.replicate h 48
theorem price {H : Type} [DecidableEq H] [Fintype H] (p : H → ℚ)
    (l z h : ℕ) (hh : h ≤ z) (hp : (univ.toList.map p).Perm ((tickets l z h).map prob))
    (f : ℕ → ℕ) (D : ℕ) (hd : 0 < D) :
    (∑ s ∈ (univ : Finset H).powerset, weight p univ s * ((f (min 4 s.card):ℚ)/D)) =
      (numer f (tickets l z h) 0:ℚ) / (D * 2048^(l+z)) := by
  unfold weight
  rw [atZero p (fun i => (f i:ℚ)/D),perm _ hp,exactNat f D hd]
  · rw [show (tickets l z h).length = l+z by simp [tickets]; omega]
  · intro a ha
    simp only [tickets,List.mem_append,List.mem_replicate] at ha
    omega
#print axioms price
end Short2755.Primary.RootGame.Alias29.Saturate
