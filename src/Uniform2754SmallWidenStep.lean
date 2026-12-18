import Uniform2754ChainCompactEndLayout
namespace Uniform2754.Small.Widen
open Finset _root_.Alias29.Radix ChainCompact
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option exponentiation.threshold 240000
section
variable (bits : ℕ)
theorem head (n : ℕ) (f : ℕ → ℕ) :
    encode ((2:ℕ)^bits) (n+1) f = f 0 + ((2:ℕ)^bits) * encode ((2:ℕ)^bits) n (fun i => f (i+1)) := by
  unfold encode
  rw [sum_range_succ',add_comm,mul_sum,pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem zip (n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i < n, f i < ((2:ℕ)^bits)) (hg : ∀ i < n, g i < ((2:ℕ)^bits)) :
    encode ((2:ℕ)^bits) n f &&& encode ((2:ℕ)^bits) n g = encode ((2:ℕ)^bits) n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [encode]
  | succ n ih =>
    have p : 0 < ((2:ℕ)^bits) := by positivity
    have hf' := hf 0 (by omega)
    have hg' := hg 0 (by omega)
    rw [head,head,head,←Nat.mod_add_div (_ &&& _) ((2:ℕ)^bits),Nat.and_div_two_pow,Nat.and_mod_two_pow,
      Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hf',Nat.mod_eq_of_lt hg',
      Nat.add_mul_div_left _ _ p,Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt hf',Nat.div_eq_of_lt hg',
      zero_add,zero_add,ih _ _ (fun i hi => hf _ (by omega)) (fun i hi => hg _ (by omega))]

end
def stage (z d n : ℕ) := encode (2^(1536*d)) n (fieldAt (480*d) z)
def lowMask (d n : ℕ) := End.assemble (1536*(2*d)) (fun _ => 2^(480*d)-1) n
def step (z d n : ℕ) :=
  let lo := z &&& lowMask d n
  lo + ((z-lo) <<< (1056*d))

theorem split (z a i : ℕ) :
    fieldAt (2*a) z i =
    fieldAt a z (2*i) + 2^a * fieldAt a z (2*i+1) := by
  unfold fieldAt
  simp only [Nat.shiftRight_eq_div_pow]
  rw [show 2*a*i = a*(2*i) by ring,show 2*a = a+a by omega,pow_add,
    ←Nat.mod_add_div ((z/2^(a*(2*i)))%(2^a*2^a)) (2^a),
    Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.mod_mul_right_div_self,
    Nat.div_div_eq_div_mul,←pow_add,show a*(2*i)+a=a*(2*i+1) by ring]

theorem pick (z d n : ℕ) :
    stage z (2*d) n &&& lowMask d n =
    encode (2^(1536*(2*d))) n (fun i => fieldAt (480*d) z (2*i)) := by
  have sm (i : ℕ) (_ : i<n) : fieldAt (480*(2*d)) z i < 2^(1536*(2*d)) :=
    (Nat.mod_lt _ (by positivity : 0 < 2^(480*(2*d)))).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have mm (i : ℕ) (_ : i<n) : 2^(480*d)-1 < (2:ℕ)^(1536*(2*d)) :=
    lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide))
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [stage,lowMask,End.assemble_eq,zip _ _ _ _ sm mm]
  unfold encode
  refine sum_congr rfl ?_
  intro i _
  dsimp only
  rw [Nat.and_two_pow_sub_one_eq_mod,show 480*(2*d) = 2*(480*d) by omega,
    split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
  exact Nat.mod_lt _ (by positivity)

theorem separate (z d n : ℕ) :
    stage z (2*d) n =
      encode (2^(1536*(2*d))) n (fun i => fieldAt (480*d) z (2*i)) +
      2^(480*d)*encode (2^(1536*(2*d))) n (fun i => fieldAt (480*d) z (2*i+1)) := by
  unfold stage encode
  rw [mul_sum,←sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [show 480*(2*d) = 2*(480*d) by omega,split,add_mul,mul_assoc]

theorem interleave (a n : ℕ) (f : ℕ → ℕ) :
    encode (2^a) (2*n) f =
    encode (2^(a*2)) n (fun i => f (2*i)) +
    2^a*encode (2^(a*2)) n (fun i => f (2*i+1)) := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    unfold encode at *
    rw [sum_range_succ,sum_range_succ,ih,sum_range_succ (n:=n),sum_range_succ (n:=n),
      pow_succ (2^a) (2*n),pow_mul 2 a 2,pow_mul (2^a) 2 n]
    ring

theorem step_eq (z d n : ℕ) :
    step (stage z (2*d) n) d n = stage z d (2*n) := by
  simp only [step,pick]
  rw [separate,Nat.add_sub_cancel_left,Nat.shiftLeft_eq,stage,interleave,
    show 1536*(2*d)=1536*d*2 by omega]
  congr 1
  rw [mul_right_comm,←pow_add,show 480*d+1056*d=1536*d by omega]
#print axioms step_eq
end Uniform2754.Small.Widen
