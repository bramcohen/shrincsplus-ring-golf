import Alias29BinCodec
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 70000
theorem binCap (b s m k a c i : ℕ) : ∑ j, bins b s m k a c i j ≤ 2^140 := by
  have h (j : Fin 12) : bins b s m k a c i j ≤ 2^136 :=
    (Nat.mod_lt _ (by decide : FastRows.base>0)).le
  refine (sum_le_sum (fun j _ => h j)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  decide +kernel
theorem gainCap (b s k a c i : ℕ) : ∑ j, gain b s k a c i j ≤ 2^140 :=
  le_trans (sum_le_sum fun j _ => Nat.sub_le _ _) (binCap b s 2 k a c i)
theorem gainZero (b s k a c i : ℕ) (h : a+c=0) (j : Fin 12) : gain b s k a c i j = 0 := by
  simp only [gain,bins,Integer.grid,if_pos h,Nat.sub_self]
theorem emptyGain (v : Convolve.Kernel) (h : ∑ j, v j < Integer.B)
    (e : Convolve.reversed Integer.B v = 0) (j : Fin 12) : v j = 0 := by
  have u := readReversed v h
  rw [e,Integer.summed] at u
  simp at u
  have t : v j ≤ ∑ i, v i := single_le_sum (fun i _ => Nat.zero_le (v i)) (mem_univ _)
  omega
theorem endGain (b s k a c i : ℕ)
    (hs : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (hk : k≠0) (ht : k+a+c≤6) (hi : i≤k+a+c)
    (h : Convolve.reversed Integer.B (gain b s k a c i) ≠ 0) : i<k+a+c ∧ 0<a+c := by
  have ne : ¬∀ j, gain b s k a c i j=0 := by
    intro u;exact h (by simp [Convolve.reversed,Radix.pack,u])
  constructor
  · by_contra hh
    apply ne
    intro j
    rw [gain,(binsOrder _ _ _ _ _ _ j hs hb hk ht hi).2 (by omega),Nat.sub_self]
  · exact Nat.pos_of_ne_zero fun he => ne (gainZero _ _ _ _ _ _ he)
#print axioms emptyGain
#print axioms endGain
end Short2755.Primary.RootGame.Alias29.Reentry
