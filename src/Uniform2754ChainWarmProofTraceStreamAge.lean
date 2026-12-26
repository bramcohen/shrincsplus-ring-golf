import Uniform2754ChainWarmProofTraceLight
namespace WarmCore.Intake.Light
open Token
set_option exponentiation.threshold 65536
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

private theorem acc_le (f : Nat → Nat) (n b : Nat) (h : ∀ i, i < n → f i ≤ b) :
    accumulate f n ≤ n*b := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [accumulate,Nat.succ_mul]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

private theorem limb (l j data : Nat) (hl : l ≤ 9) (hj : j ≤ l+l+1) :
    Bits.part 1024 (Packet.fee l data) j ≤ 2^524 := by
  have all : ((List.range 10).all fun n =>
    (List.range (n+n+2)).all fun t =>
      decide (Bits.part 1024 ((2^524-1) * Packet.units (n+n+1)) t =
        2^(1024-500)-1)) = true := by decide +kernel
  have mask := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp all l (List.mem_range.mpr (by omega))) j
      (List.mem_range.mpr (by omega)))
  unfold Packet.fee
  dsimp only
  rw [Bits.fixed _ _ _ _ _ mask]
  apply Nat.le_of_lt
  rw [Nat.div_lt_iff_lt_mul (by decide +kernel : 0 < 2^500),←Nat.pow_add]
  exact Nat.mod_lt _ (by decide +kernel : 0 < 2^1024)

theorem state_le (s : Setup) (n k i g c F G C : Nat) :
    s.state (n+1) k i g c F G C ≤ 2^524 := by
  rw [Setup.state,clip]
  split
  · exact Nat.zero_le _
  next hl =>
    unfold Flow.trim
    dsimp only
    split
    · exact Nat.zero_le _
    unfold read Setup.rank rows Flow.price
    rw [Flow.memo_eq]
    apply limb _ _ _ (by omega)
    split <;> omega

private theorem factor (q a b t c C : Nat) (hq : q ≤ 28) (ha : a ≤ 2048) (hb : b ≤ 2048)
    (hc : c ≤ q-t) (hC : C ≤ c) :
    a^c * ((1+4*1)^C * ((1+2*1)^(c-C) * (a+b*1)^(q-(t+c)))) ≤ 10240^28 := by
  have u := Nat.pow_le_pow_left (by decide : 1+2*1 ≤ 5) (c-C)
  have v := Nat.pow_le_pow_left (show a+b*1 ≤ 10240 by omega) (q-(t+c))
  have w := Nat.mul_le_mul (Nat.pow_le_pow_left ha c)
    (Nat.mul_le_mul (Nat.le_refl (5^C)) (Nat.mul_le_mul u v))
  apply Nat.le_trans w
  rw [←Nat.mul_assoc (5^C),←Nat.pow_add,Nat.add_sub_of_le hC,
    ←Nat.mul_assoc,←Nat.mul_pow,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem state_age (s : Setup) (n k i g F G a b : Nat)
    (hq : s.q ≤ 28) (ha : a ≤ 2048) (hb : b ≤ 2048) :
    foldAge (s.state (n+1)) s.q a b 1 k i g F G < large := by
  unfold foldAge
  apply Nat.lt_of_le_of_lt (acc_le _ _ (2*(2^524*10240^28)) _)
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show s.q-(k+i+g)+1 ≤ 29 by omega))
      (by decide +kernel)
  intro c hc
  apply Nat.le_trans (acc_le _ _ (2^524*10240^28) _)
  · exact Nat.mul_le_mul_right _ (by omega)
  intro C hC
  exact Nat.mul_le_mul (state_le s n k i g c F G C)
    (factor s.q a b (k+i+g) c C hq ha hb (by omega) (by omega))

#print axioms state_age
end WarmCore.Intake.Light
