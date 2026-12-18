import Uniform2754ChainWarmProofTraceLagHornerFinal
namespace WarmCore.Intake.Light.Lag.Horner
open Polynomial Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
variable {R : Type} [CommSemiring R]

def mass (word i f : ℕ) := (word >>> (field*(2*i+f))) % (1 <<< field)

theorem mass_step (word i f : ℕ) :
    mass (word >>> (2*field)) i f = mass word (i+1) f := by
  unfold mass
  simp only [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,←pow_add]
  rw [show 2*field+field*(2*i+f)=field*(2*(i+1)+f) by ring]

def slotSum (q L : ℕ) (rich : Bool) (n word : ℕ) (x : R) (i : ℕ) :=
  ((mass word i 0 : R)*ordinary q L x^(n-i) +
    (mass word i 1 : R)*(ordinary q L x^(n-i-1)*promoted q L rich 2 x)) *
    promoted q L rich 1 x ^ i

theorem slot_shift (q L : ℕ) (rich : Bool) (n word : ℕ) (x : R) (i : ℕ) :
    slotSum q L rich n word x (i+1) =
      slotSum q L rich (n-1) (word >>> (2*field)) x i * promoted q L rich 1 x := by
  simp only [slotSum,mass_step,show n-(i+1)=n-1-i by omega,pow_succ,mul_assoc]

theorem base_expand (q L : ℕ) (rich : Bool) (n word : ℕ) (x : R) (j : ℕ) :
    baseSum q L rich n word x j = ∑ i ∈ range j, slotSum q L rich n word x i := by
  induction j generalizing n word with
  | zero => simp [baseSum]
  | succ j ih =>
    by_cases hw : word=0
    · simp [hw,baseSum,slotSum,mass,Nat.shiftRight_eq_div_pow]
    rw [baseSum,if_neg hw,ih,Finset.sum_range_succ']
    simp only [slot_shift,←Finset.sum_mul]
    have z : mass word 0 0 = word % (1 <<< field) := by simp [mass]
    have o : mass word 0 1 = (word >>> field) % (1 <<< field) := by simp [mass]
    rw [slotSum,z,o]
    simp only [Nat.sub_zero,pow_zero,mul_one,add_assoc]

noncomputable def splitFactor (u : R) (w : ℕ) : R[X] := C u + C (w : R) * X

theorem advance (P : R[X]) (u : R) (w t : ℕ) :
    (P*splitFactor u w).coeff t =
      P.coeff t*u + (w:R)*(if t=0 then 0 else P.coeff (t-1)) := by
  rw [splitFactor,mul_add,coeff_add,coeff_mul_C,←mul_assoc]
  cases t with
  | zero => simp
  | succ n => simp [coeff_mul_X,mul_comm]

theorem arrivals (u : R) (w j t : ℕ) :
    ((splitFactor u w)^j).coeff t =
      (Nat.choose j t:R) * (w:R)^t * u^(j-t) := by
  unfold splitFactor
  rw [add_comm,add_pow,finsetSum_coeff]
  by_cases h : t ≤ j
  · rw [Finset.sum_eq_single_of_mem t (mem_range.mpr (by omega))]
    · rw [mul_pow,←map_pow,←map_pow,coeff_mul_natCast,coeff_mul_C,coeff_C_mul_X_pow]
      simp
      ring
    intro i _ hi
    rw [mul_pow,←map_pow,←map_pow,coeff_mul_natCast,coeff_mul_C,coeff_C_mul_X_pow]
    simp [hi,Ne.symm hi]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero,zero_mul]
    apply Finset.sum_eq_zero
    intro i hi
    have hn : i ≠ t := by have := mem_range.mp hi; omega
    rw [mul_pow,←map_pow,←map_pow,coeff_mul_natCast,coeff_mul_C,coeff_C_mul_X_pow]
    simp [hn,Ne.symm hn]

#print axioms base_expand
#print axioms arrivals
