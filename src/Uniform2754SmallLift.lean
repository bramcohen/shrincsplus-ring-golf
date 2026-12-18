import Uniform2754ChainCompactCell
namespace Uniform2754.ChainCompact.Cell
open Finset _root_.Alias29.Radix _root_.Alias29.Integer
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option exponentiation.threshold 200000
theorem head459 (n : ℕ) (f : ℕ → ℕ) :
    encode (2^459) (n+1) f = f 0 + (2^459) * encode (2^459) n (fun i => f (i+1)) := by
  unfold encode
  rw [sum_range_succ',add_comm,mul_sum,pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem zip459 (n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i < n, f i < (2^459)) (hg : ∀ i < n, g i < (2^459)) :
    encode (2^459) n f &&& encode (2^459) n g = encode (2^459) n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [encode]
  | succ n ih =>
    have p : 0 < (2^459) := by decide
    have hf' := hf 0 (by omega)
    have hg' := hg 0 (by omega)
    rw [head459,head459,head459,←Nat.mod_add_div (_ &&& _) (2^459),Nat.and_div_two_pow,Nat.and_mod_two_pow,
      Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hf',Nat.mod_eq_of_lt hg',
      Nat.add_mul_div_left _ _ p,Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt hf',Nat.div_eq_of_lt hg',
      zero_add,zero_add,ih _ _ (fun i hi => hf _ (by omega)) (fun i hi => hg _ (by omega))]

theorem mult_geom (n : ℕ) : multiplier n = encode (2^459) n (fun _ => 1) := by
  have e : (2^459-1)*encode (2^459) n (fun _ => 1) + 1 = (2^459)^n := by
    induction n with
    | zero => simp [encode]
    | succ n ih =>
      unfold encode at *
      rw [sum_range_succ,mul_add,one_mul,pow_succ' (2^459) n,add_right_comm,ih]
      rw [show (2^459)^n + (2^459-1)*(2^459)^n = (2^459-1+1)*(2^459)^n by ring]
      rw [Nat.sub_add_cancel (by decide)]
  unfold multiplier
  rw [pow_mul,←e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

theorem mask_geom (n : ℕ) :
    mask n = encode (2^459) n (fun i => (2^21-1)*2^(21*i)) := by
  rw [mask,geom]
  unfold encode
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  change (2^21-1)*(1*(2^480)^i) = _
  rw [one_mul,mul_assoc,←pow_mul,←pow_mul,←pow_add,show 21*i+459*i=480*i by omega]

theorem andField (x e : ℕ) :
    x &&& ((2^21-1)*2^e) = (x >>> e % 2^21)*2^e := by
  have hp : 0 < (2:ℕ)^e := by positivity
  rw [←Nat.mod_add_div (x &&& _) (2^e),Nat.and_mod_two_pow,Nat.and_div_two_pow,
    Nat.mul_mod_left,Nat.and_zero,zero_add,Nat.mul_div_cancel _ hp,
    Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,mul_comm]

theorem liftPart_eq (n x : ℕ) (hn : n ≤ 20) :
    liftPart n x = encode B n (fieldAt 21 x) := by
  let y := x % 2^(21*n)
  have a : y*multiplier n = encode (2^459) n (fun _ => y) := by
    rw [mult_geom]; simp only [encode,mul_sum,one_mul]
  have hy : y < 2^459 :=
    (Nat.mod_lt _ (show 0 < 2^(21*n) by positivity)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hm (i : ℕ) (hi : i<n) : (2^21-1)*2^(21*i) < 2^459 := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show (2:ℕ)^21-1 < 2^21 by decide)
      (show 0 < (2:ℕ)^(21*i) by positivity))
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold liftPart
  change y * multiplier n &&& mask n = _
  rw [a,mask_geom,zip459 _ _ _ (fun _ _ => hy) hm]
  unfold encode
  refine sum_congr rfl ?_
  intro i hi
  have h := mem_range.mp hi
  have cut : (y >>> (21*i)) % 2^21 = fieldAt 21 x i := by
    unfold y fieldAt
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
      show 21*n = 21*i+(21*n-21*i) by omega,pow_add,Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))]
  dsimp only
  rw [andField,cut,mul_assoc,←pow_mul,←pow_add,show 21*i+459*i=480*i by omega,pow_mul]
  rfl
theorem concat (f : ℕ → ℕ) (k n : ℕ) :
    encode B (k+n) f = encode B k f + (encode B n (fun j => f (k+j)) <<< (480*k)) := by
  unfold encode
  rw [sum_range_add,Nat.shiftLeft_eq,pow_mul,sum_mul]
  congr 1
  refine sum_congr rfl ?_
  intro i _
  rw [pow_add,mul_assoc,mul_comm (B^k)]
  rfl

theorem section_eq (u k n : ℕ) (hn : n ≤ 20) (hk : k+n ≤ 48) :
    encode B n (fun i => fieldAt 21 u (min 48 (k+i))) =
    liftPart n (u >>> (21*k)) := by
  rw [liftPart_eq _ _ hn]
  unfold encode
  refine sum_congr rfl ?_
  intro i hi
  have := mem_range.mp hi
  dsimp only
  rw [min_eq_right (by omega)]
  unfold fieldAt
  rw [Nat.mul_add,Nat.shiftRight_add]

theorem lift49_eq (u : ℕ) : lift49 u = inflate u := by
  let f := fun i => fieldAt 21 u (min 48 i)
  have first : encode B 20 f = liftPart 20 u := by
    simpa [f] using section_eq u 0 20 (by decide) (by decide)
  have last : encode B 18 (fun i => f (48+i)) = ((u >>> 1008) % 2^21) * rep 18 := by
    rw [geom]
    unfold encode
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro i _
    dsimp only [f]
    rw [min_eq_left (by omega),one_mul]
    rfl
  rw [inflate,spread_eq]
  change lift49 u = encode B 66 f
  rw [concat f 48 18,concat f 40 8,concat f 20 20,first,last]
  unfold f
  rw [section_eq u 40 8 (by decide) (by decide),section_eq u 20 20 (by decide) (by decide)]
  rfl
#print axioms lift49_eq
end Uniform2754.ChainCompact.Cell
