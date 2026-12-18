import Alias29Radix
namespace Alias29.CDF
open Finset Radix
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
abbrev Quad := Fin 4 → ℕ
abbrev Shift := Fin 4 → Fin 9
def R : ℕ := 2^24
def idx (x : Quad) := x 0 + 17*x 1 + 289*x 2 + 4913*x 3
def off (s : Shift) : Quad := fun i => (s i).val
theorem inject (x y : Quad) (hx : ∀ i, x i ≤ 16) (hy : ∀ i, y i ≤ 16) (h : idx x = idx y) :
    x = y := by
  unfold idx at h
  have a := hx 0; have b := hx 1; have c := hx 2; have d := hx 3
  have e := hy 0; have f := hy 1; have g := hy 2; have j := hy 3
  have h0 : x 0 = y 0 := by omega
  have h1 : x 1 = y 1 := by omega
  have h2 : x 2 = y 2 := by omega
  have h3 : x 3 = y 3 := by omega
  funext i
  fin_cases i <;> assumption
theorem atPower (a n : ℕ) : unpack R a n = a / R^n % R := by
  induction n generalizing a with
  | zero => simp [unpack]
  | succ n ih => rw [unpack,ih,Nat.div_div_eq_div_mul,pow_succ']
variable {A : Type} [Fintype A] (v : A → Quad)
def table := ∑ z, R^idx (v z)
def kernel := ∑ s : Shift, R^idx (off s)
def degree (z : A × Shift) := idx (v z.1 + off z.2)
theorem multiply : table v * kernel = pack R (fun _ => 1) (degree v) := by
  rw [table,kernel,pack,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [one_mul,← pow_add]
  congr 1
  simp only [degree,idx,Pi.add_apply]
  ring
variable (hv : ∀ z i, v z i ≤ 8) (ha : Fintype.card A ≤ 2048)
include hv
theorem single (x : Quad) (hx : ∀ i, x i ≤ 8) (z : A) :
    (∑ s : Shift, if degree v (z,s) = idx x then 1 else 0 : ℕ) =
    if v z ≤ x then 1 else 0 := by
  have eq (s : Shift) (h : degree v (z,s) = idx x) : v z + off s = x :=
    inject _ _ (fun i => Nat.add_le_add (hv z i) (Nat.le_of_lt_succ (s i).isLt))
      (fun i => le_trans (hx i) (by decide)) h
  split
  · rename_i h
    let s : Shift := fun i => ⟨x i - v z i, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (hx i))⟩
    have hs : v z + off s = x := by
      funext i
      exact Nat.add_sub_of_le (h i)
    rw [sum_eq_single s]
    · exact if_pos (congrArg idx hs)
    · intro b _ ne
      refine if_neg fun e => ne ?_
      funext i
      apply Fin.ext
      exact Nat.add_left_cancel ((congrFun (eq b e) i).trans (congrFun hs i).symm :
        v z i + (b i).val = v z i + (s i).val)
    · simp
  · rename_i h
    apply sum_eq_zero
    intro b _
    exact if_neg fun e => h (fun i => le_trans (Nat.le_add_right _ _) (congrFun (eq b e) i).le)
include ha
theorem prefixCount (x : Quad) (hx : ∀ i, x i ≤ 8) :
    table v * kernel / R^idx x % R = (univ.filter fun z => v z ≤ x).card := by
  rw [← atPower,multiply,recover R _ _ 83521]
  · rw [atDegree,sum_filter,Fintype.sum_prod_type]
    simp only [single v hv x hx, ← sum_filter, sum_const,smul_eq_mul,mul_one]
  · intro z
    have bound (i : Fin 4) := hv z.1 i
    have a := bound 0; have b := bound 1; have c := bound 2; have d := bound 3
    simp only [degree,idx,off,Pi.add_apply]
    omega
  · simp only [sum_const,card_univ,smul_eq_mul,mul_one,Fintype.card_prod]
    have h : Fintype.card Shift = 6561 := by simp [Shift]
    rw [h]
    unfold R
    omega
  · have a := hx 0; have b := hx 1; have c := hx 2; have d := hx 3
    unfold idx
    omega
#print axioms prefixCount
end Alias29.CDF
