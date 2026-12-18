import Alias29Radix
namespace Alias29.Radix
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {S : Type} [Fintype S] (R : ℕ) (a : S → ℕ) (w : S → Fin 12 → ℕ)
def zipRow (f : Fin 12 → ℕ) := ∑ i, f i * R^i.val
def flat (x : S × Fin 12) := x.2.val+12*a x.1
def weight2 (x : S × Fin 12) := w x.1 x.2
theorem mix :
    pack (R^12) (fun s => zipRow R (w s)) a = pack R (weight2 w) (flat a) := by
  rw [pack,pack,Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  rw [zipRow,sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [weight2,flat,pow_add,pow_mul,mul_assoc]
theorem unmix (u : ℕ) (i : Fin 12) :
    atDegree (weight2 w) (flat a) (i.val+12*u) = atDegree (fun s => w s i) a u := by
  rw [atDegree,atDegree,sum_filter,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  rw [sum_eq_single i]
  · simp [flat,weight2]
  · intro j _ h
    simp only [flat]
    exact if_neg (by have : j.val ≠ i.val := fun e => h (Fin.ext e); omega)
  · simp
theorem recoverTwo (hn : ∀ s, a s ≤ 6) (hw : (∑ s, ∑ i, w s i) < R)
    (u : ℕ) (hu : u ≤ 6) (i : Fin 12) :
    unpack R (pack (R^12) (fun s => zipRow R (w s)) a) (i.val+12*u) =
      atDegree (fun s => w s i) a u := by
  rw [mix,recover R _ _ 84,unmix]
  · intro x
    have := hn x.1
    simp only [flat]
    omega
  · rw [Fintype.sum_prod_type]; exact hw
  · omega
#print axioms recoverTwo
end Alias29.Radix
