import Alias29IntegerAdjusted
import Alias29Convolve
import Alias29FieldOps
-- measurement only, never merge: StrataKtcT4 cee444f0a
set_option debug.skipKernelTC true
section
namespace Alias29.Integer
open Finset Radix
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 60000
theorem summed (f : ℕ → ℕ) (n : ℕ) : summ f n = ∑ i ∈ range n, f i := by
  induction n <;> simp [summ,sum_range_succ, *]
theorem shifted (v n : ℕ) : v <<< (W*n) = v * B^n := by
  rw [Nat.shiftLeft_eq,B,pow_mul]
theorem asDigits (f : ℕ → ℕ) (n : ℕ) : digits f n = encode B n f := by
  unfold encode
  induction n <;> simp [digits,shifted,sum_range_succ, *]
theorem readLane (n x v r : ℕ) (hr : r < 65) :
    unpack B (lane n x v) r = unpack B (x*v) (n+r) := by
  rw [lane,clipEntry _ _ _ _ hr]
  exact shiftEntry W _ _ _
theorem joinDigits (m n : ℕ) (f : ℕ → ℕ) :
    encode B (m+n) f = encode B m f + encode B n (fun j => f (m+j)) * B^m := by
  rw [encode,encode,encode,sum_range_add,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add,mul_comm (B^m),mul_assoc]
theorem repr (n x : ℕ) :
    encode B n (unpack B x) + x/B^n * B^n = x := by
  induction n generalizing x with
  | zero => simp [encode]
  | succ n ih =>
    rw [add_comm n 1,joinDigits,pow_add,pow_one,←Nat.div_div_eq_div_mul]
    have he : (fun i => unpack B x (1+i)) = unpack B (x/B) := by
      funext i;rw [add_comm,unpack]
    rw [he,mul_comm B (B^n),←mul_assoc,add_assoc,←add_mul,ih]
    simp [encode,unpack,mul_comm,Nat.mod_add_div]
theorem fit (x : ℕ) (hx : x < B^66) : encode B 66 (unpack B x) = x := by
  simpa only [Nat.div_eq_of_lt hx,zero_mul,add_zero] using repr 66 x
theorem reverseRow (f : ℕ → ℕ) :
    digits (fun j => f (11-j)) 12 = Convolve.reversed B (fun j => f j.val) := by
  rw [asDigits,encode,Convolve.reversed,pack]
  simp only [Convolve.flipAt]
  trans ∑ j ∈ range 12, f j * B^(11-j)
  · rw [← Finset.sum_range_reflect (fun j => f j * B^(11-j)) 12]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show 11-(12-1-i)=i by omega]
  exact (Fin.sum_univ_eq_sum_range (fun j => f j * B^(11-j)) 12).symm
#print axioms fit
end Alias29.Integer
end
section
namespace Alias29.Integer
open Finset Radix
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 70000
def capFive (x : Five) (m : ℕ) :=
  x.a ≤ m ∧ x.b ≤ m ∧ x.c ≤ m ∧ x.d ≤ m ∧ x.e ≤ m
theorem bumpCap (p x y m : ℕ) (hp : p ≤ 2048) (hx : x ≤ m) (hy : y ≤ m) :
    bump p x y ≤ m*2048 := by
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_left (2048-p) hx) (Nat.mul_le_mul_left p hy)) ?_
  rw [←add_mul,Nat.sub_add_cancel hp,mul_comm]
theorem initCap (k i : ℕ) (sq : Bool) (hi : i ≤ 4) : cellNum k i sq ≤ denom := by
  by_cases hk : k ≥ 4
  · simp [cellNum,hk]
  interval_cases k <;> interval_cases i <;> cases sq <;> decide +kernel
theorem batchCap (k : ℕ) (sq : Bool) (l : List ℕ) (h : ∀ j ∈ l, j ≤ 2048) :
    capFive (batch (fun i => cellNum k i sq) l) (denom*2048^l.length) := by
  induction l with
  | nil =>
    simp only [List.length_nil,pow_zero,mul_one,batch,List.foldr_nil,capFive]
    exact ⟨initCap k 0 sq (by decide),initCap k 1 sq (by decide),initCap k 2 sq (by decide),
      initCap k 3 sq (by decide),initCap k 4 sq (by decide)⟩
  | cons p l ih =>
    have hp := h p (by simp)
    obtain ⟨a,b,c,d,e⟩ := ih (fun j hj => h j (by simp [hj]))
    rw [List.length_cons,pow_succ,←mul_assoc]
    exact ⟨bumpCap _ _ _ _ hp a b,bumpCap _ _ _ _ hp b c,bumpCap _ _ _ _ hp c d,
      bumpCap _ _ _ _ hp d e,bumpCap _ _ _ _ hp e e⟩
theorem amountCap (k l z h : ℕ) (sq : Bool) (hh : h ≤ z) :
    amount k l z h sq ≤ denom*2048^(l+z) := by
  have len : (tickets l z h).length = l+z := by simp [tickets];omega
  have valid : ∀ j ∈ tickets l z h, j ≤ 2048 := by
    intro j hj; simp [tickets,List.mem_replicate] at hj; omega
  simpa only [len,amount] using (batchCap k sq _ valid).1
theorem ceilCap (x y m : ℕ) (hy : y > 0) (h : x ≤ y*m) : ceil x y ≤ m := by
  rw [ceil,Nat.div_le_iff_le_mul_add_pred hy]
  omega
theorem pointCap (k M D T N r : ℕ) (ht : T>0) (hn : N>0) (hm : M ≤ T) :
    point k M D T N r ≤ S := by
  unfold point
  dsimp only
  split
  · exact ceilCap _ _ _ ht (Nat.mul_le_mul_right _ hm)
  split
  · rename_i h
    apply ceilCap _ _ _ (by positivity)
    apply Nat.mul_le_mul_right
    rw [mul_comm _ T,←mul_assoc]
    exact le_trans (by omega : D ≤ M*N*2^r) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm))
  · rename_i h
    have hd : 0 < D := by omega
    exact ceilCap _ _ _ (by positivity)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le _ _) hm))
#print axioms pointCap
end Alias29.Integer
namespace Alias29.Integer
open Radix
set_option exponentiation.threshold 65000
theorem readTerminal (u q k l z h i : ℕ) (hu : 0 < u) (hh : h ≤ z) (hi : i < 66) :
    unpack B (terminal u q k l z h) i =
    point k (amount k l z h false) (amount k l z h true * top u q * 2^16)
      (denom*2048^(l+z)) (bot u k) i := by
  rw [terminal,asDigits,extract _ (by decide) _ _ _ i hi]
  intro j _
  have hm := amountCap k l z h false hh
  have hp : 0 < zm := by decide +kernel
  have hd : 0 < denom := by decide +kernel
  exact lt_of_le_of_lt (pointCap _ _ _ _ _ _ (by positivity) (by unfold bot; positivity) hm)
    (show S < B by decide)
#print axioms readTerminal
end Alias29.Integer
end
section
namespace Alias29.Integer
set_option maxHeartbeats 2200000
def inc (x : Five) := x.a ≤ x.b ∧ x.b ≤ x.c ∧ x.c ≤ x.d ∧ x.d ≤ x.e
def below (x : Five) (w : ℕ) (y : Five) :=
  x.a ≤ w*y.a ∧ x.b ≤ w*y.b ∧ x.c ≤ w*y.c ∧ x.d ≤ w*y.d ∧ x.e ≤ w*y.e
def allLate (k n : ℕ) := batch (fun i => cellNum k i false) (List.replicate n 24)
theorem lateNext (k n : ℕ) : allLate k (n+1) = push 24 (allLate k n) := by
  rw [allLate,List.replicate_succ];rfl
theorem lateInc (k n : ℕ) : inc (allLate k n) := by
  induction n with
  | zero =>
    by_cases h : k≥4
    · simp [allLate,batch,cellNum,h,inc]
    interval_cases k <;> unfold inc <;> decide +kernel
  | succ n ih =>
    rw [lateNext]
    simp only [inc,push,bump] at *
    omega
theorem advance (p w : ℕ) (x y : Five) (h : below x w y) (j : inc y)
    (hp : p=0 ∨ p=6 ∨ p=24 ∨ p=48) :
    below (push p x) ((if p=48 then 2 else 1)*w) (push 24 y) := by
  have a := Nat.mul_le_mul_left w j.1
  have b := Nat.mul_le_mul_left w j.2.1
  have c := Nat.mul_le_mul_left w j.2.2.1
  have d := Nat.mul_le_mul_left w j.2.2.2
  rcases hp with rfl|rfl|rfl|rfl <;>
    simp only [below,push,bump,mul_add,mul_assoc,show 2048-24=(2024:ℕ) by decide,show ∀ x, w*(2024*x)=2024*(w*x) from fun x => mul_left_comm _ _ _,
      show ∀ x, w*(24*x)=24*(w*x) from fun x => mul_left_comm _ _ _] at * <;>
    norm_num <;> omega
#print axioms advance
end Alias29.Integer
namespace Alias29.Integer
set_option maxHeartbeats 2300000
theorem listLate (k : ℕ) (l : List ℕ)
    (hp : ∀ p ∈ l, p=0 ∨ p=6 ∨ p=24 ∨ p=48) :
    below (batch (fun i => cellNum k i false) l) (2^l.count 48) (allLate k l.length) := by
  induction l with
  | nil => simp [below,batch,allLate]
  | cons p l ih =>
    specialize ih (fun i hi => hp i (by simp [hi]))
    have e := advance _ _ _ _ ih (lateInc k l.length) (hp p (by simp))
    rw [List.length_cons,lateNext,List.count_cons]
    by_cases h : p=48
    · subst p;simpa [pow_succ',batch] using e
    simpa [h,batch] using e
theorem zeros (n : ℕ) (l : List ℕ) (f : ℕ → ℕ) :
    (batch f (List.replicate n 0 ++ l)).a = 2048^n * (batch f l).a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    change bump 0 (batch f _).a (batch f _).b = _
    rw [bump,ih,pow_succ',mul_assoc];simp
theorem amountLate (k l z h n : ℕ) (hh : h ≤ z) (hn : l+z ≤ n) :
    2048^(n-(l+z)) * amount k l z h false ≤ 2^h * amount k 0 n 0 false := by
  let L := List.replicate (n-(l+z)) 0 ++ tickets l z h
  have hp : ∀ p ∈ L, p=0 ∨ p=6 ∨ p=24 ∨ p=48 := by
    intro p ht;simp [L,tickets,List.mem_replicate] at ht;omega
  have hc : L.count 48 = h := by simp [L,tickets,List.count_replicate]
  have hl : L.length = n := by simp [L,tickets];omega
  have e := (listLate k L hp).1
  rw [hc,hl] at e
  unfold L at e
  rw [zeros] at e
  simpa only [amount,tickets,List.replicate_zero,List.nil_append,List.append_nil,Nat.sub_zero,allLate] using e
#print axioms amountLate
end Alias29.Integer
end
