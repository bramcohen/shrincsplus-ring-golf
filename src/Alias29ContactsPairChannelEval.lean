import Alias29ContactsPairEval
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 11800

theorem linePoly (L R : ℕ) (m : Mask) (P T : ℕ → ℕ) (a : Fin 3)
    (h : ∀ i, i<L → T i ≤ P i) :
    poly L R (fun s => lineItem m (P s) (T s) a) = lineItem m (poly L R P) (poly L R T) a := by
  unfold poly lineItem
  split_ifs <;> simp only [zero_mul,sum_const_zero,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
  simp only [Nat.sub_mul]
  rw [←sum_tsub_distrib]
  exact fun i hi => Nat.mul_le_mul_right _ (h i (mem_range.mp hi))

variable (u b k : ℕ) (n : Bool → ℕ) (coarse i out : Bool) (a : Fin 3)
def channelEval (R : ℕ) :=
  ∑ d : Mask, if pending d=out then
    lineItem (needMask i d) (evalAt u b k n (needMask i d) false d coarse R)
      (evalAt u b k n (needMask i d) true d coarse R) a else 0

theorem channelPoly (R : ℕ) :
    poly (populationSize k n+1) R (fun s => channel u b k n coarse i out s a) =
      channelEval u b k n coarse i out a R := by
  simp only [channel,poly,channelEval,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  split
  · rename_i h
    exact (linePoly _ _ _ _ _ a (coeffThin u b k n (needMask i d) d coarse)).trans
      (by rw [polyCoeff,polyCoeff])
  rename_i h
  simp
theorem readChannel (R s : ℕ) (h : channelEval u b k n coarse i out a 1<R)
    (hs : s<populationSize k n+1) :
    unpack R (channelEval u b k n coarse i out a R) s = channel u b k n coarse i out s a := by
  rw [←channelPoly] at h ⊢
  exact polyExtract h hs
#print axioms readChannel
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
