import Alias29ContactsPairPermute
import Alias29ContactsPairChannelEval
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11600

variable (u b k d : ℕ) (m : Mask) (v : Bool) (R : ℕ)
def mixedFree :=
  let t := fun _ : Fin 4 => cap b+1
  let U := booth u b (fun _ => false) .pending (some false) v t R none
  let V := booth u b (fun _ => false) .pending (some true) v t R none
  radix b * (d.descFactorial (2*m.card) * (U+V)^(d-2*m.card)) *
    booth u b (fun _ => false) .centered none v t R none ^ k *
    ∏ i, ∑ x, seat u b m v t R i x

theorem mergedFree :
    (∑ e ∈ range (d+1), d.choose e * freeCode u b k (lanes e (d-e)) m v R) =
      mixedFree u b k d m v R := by
  let h := demand (hue (m:=m)) false
  let a := demand (hue (m:=m)) true
  have y : 2*m.card = h+a := (demandSum m).symm.trans (add_comm a h)
  simp only [freeCode,codeTerm,fees,Fintype.prod_bool,room,lanes,if_true,
    Bool.false_eq_true,if_false,mixedFree,y,←mergePowers,mul_sum,sum_mul]
  apply sum_congr rfl
  intro e _
  unfold h a
  ac_rfl

def mix (d : ℕ) (f : ℕ → ℕ) := ∑ e ∈ range (d+1), d.choose e * f e

theorem mixLine (P T : ℕ → ℕ) (a : Fin 3) (h : ∀ e,e≤d → T e ≤ P e) :
    mix d (fun e => lineItem m (P e) (T e) a) = lineItem m (mix d P) (mix d T) a := by
  unfold mix lineItem
  split_ifs <;> simp only [mul_zero,sum_const_zero,mul_add,sum_add_distrib,
    mul_left_comm _ 8,mul_left_comm _ 4,←mul_sum]
  simp only [Nat.mul_sub]
  rw [←Nat.mul_sub,←sum_tsub_distrib]
  exact fun i hi => Nat.mul_le_mul_left _ (h i (Nat.le_of_lt_succ (mem_range.mp hi)))
#print axioms mergedFree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
