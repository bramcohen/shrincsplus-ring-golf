import Alias29IntegerCap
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
