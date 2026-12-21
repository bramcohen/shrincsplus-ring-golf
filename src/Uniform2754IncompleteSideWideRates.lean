import Uniform2754IncompleteSideWideHits
namespace Uniform2754.SideEval.Wide
set_option maxHeartbeats 2200000
variable {w n L j : ℕ}

theorem countSmall (stop x i : ℕ) (hj : j ≤ 10) (hi : i < j) (hl : L*2^i ≤ 2048) :
    count L stop j x i < 65536 := by
  have h : (2:ℕ)^(10-j+i) ≤ 2^10 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  simp only [count]
  split <;> omega

theorem paidStep (stop x i fuel c : ℕ) (hi : i < j) :
    let k := count L stop j x i
    (c-(c-k))*2^(j-i) + paid L stop j x fuel (i+1) (c-k) =
      paid L stop j x (fuel+1) i c := by
  dsimp only
  simp only [paid]
  by_cases e : c ≤ count L stop j x i
  · rw [if_pos (Or.inl e),Nat.sub_eq_zero_of_le e,Nat.sub_zero]
    cases fuel <;> simp [paid]
  rw [if_neg (by omega),show c-(c-count L stop j x i) = count L stop j x i by omega]

theorem chargeEq (hw : 17 ≤ w) (hn : n ≤ 2048) (hj : j ≤ 10) (x fuel i : ℕ)
    (hl : L*2^(i+fuel) ≤ 2048) (c : ℕ → ℕ) (hc : ∀ d < n, c d ≤ 28) :
    charge w n L j fuel i (vec w n c) =
      vec w n (fun d => paid L ((2*x+1)*2^(10-j)+d) j x fuel i (c d)) := by
  induction fuel generalizing i c with
  | zero => simp [charge,paid,vec,Alias29.Radix.encode]
  | succ fuel ih =>
    by_cases hi : j ≤ i
    · rw [charge,if_pos hi]
      exact same fun d _ => by simp [paid,hi,Nat.sub_eq_zero_of_le hi]
    have lt := Nat.lt_of_not_ge hi
    have bound : L*2^i ≤ 2048 := le_trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ i+(fuel+1)))) hl
    have next : L*2^(i+1+fuel) ≤ 2048 := by rwa [show i+1+fuel = i+(fuel+1) by omega]
    rw [charge,if_neg hi]
    dsimp only
    rw [hitsEq hw hn hj lt bound x,sub0Eq hw (fun d hd => by have := hc d hd; omega)
      (fun d _ => countSmall _ x i hj lt bound),minus (fun _ _ => Nat.sub_le _ _),
      Nat.shiftLeft_eq,mul_comm _ (2^(j-i)),times,
      ih (i+1) next _ (fun d hd => (Nat.sub_le _ _).trans (hc d hd)),plus]
    apply same
    intro d hd
    rw [mul_comm (2^(j-i))]
    exact paidStep _ x i fuel (c d) lt

theorem ratesEq (hw : 17 ≤ w) (hn : n ≤ 2048) (hj : j ≤ 10) (x h c : ℕ)
    (hl : L*2^h ≤ 2048) (hc : c ≤ 28) :
    rates w n L h c j =
      vec w n (fun d => paid L ((2*x+1)*2^(10-j)+d) j x h 0 c) := by
  rw [rates,constEq hw]
  exact chargeEq hw hn hj x h 0 (by simpa using hl) _ (fun _ _ => hc)

#print axioms ratesEq
end Uniform2754.SideEval.Wide
