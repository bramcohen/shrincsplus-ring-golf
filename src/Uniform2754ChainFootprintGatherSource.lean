import Uniform2754ChainFootprintCeiling
import Uniform2754ChainPrefixProofMatRow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option exponentiation.threshold 20000000
set_option Elab.async false

theorem lifted (u b R T L : ℕ) : Lifted u b R T L := by
  intro n v m a
  obtain ⟨x,rfl⟩ := masksEquiv.surjective m
  obtain ⟨y,rfl⟩ := masksEquiv.surjective a
  rw [RapidRank.gatheredEq,← RapidRank.sumPower]
  simp only [←RapidRank.natLift,poly,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]

theorem thin (u b R T L : ℕ) : Thin u b R T L := by
  intro n m a
  obtain ⟨x,rfl⟩ := masksEquiv.surjective m
  obtain ⟨y,rfl⟩ := masksEquiv.surjective a
  rw [RapidRank.gatheredEq,RapidRank.gatheredEq]
  exact sum_le_sum fun k _ => Nat.mul_le_mul_right _ (RapidRank.thinCode u b k n R x y)

theorem rows {A : Deck} {N u b : ℕ} (h : Agrees A N u b) : Rows A N u b := by
  intro d e hd he R T i o a
  rw [Kernel.matrixEq,gridValue,poly,_root_.Alias29.Radix.encode]
  apply sum_congr rfl
  intro k hk
  have kle : k ≤ N-d := Nat.le_of_lt_succ (mem_range.mp hk)
  have pop : populationSize k (lanes e (d-e)) = k+d := by
    simp only [populationSize,lanes,Bool.false_eq_true,if_false,if_true]
    omega
  rw [← Kernel.channelPoly,pop,poly,_root_.Alias29.Radix.encode]
  apply congrArg (· * T^k)
  apply sum_congr rfl
  intro s hs
  have sle := Nat.le_of_lt_succ (mem_range.mp hs)
  have agree := h e (d-e) (by omega) i o a
  rw [show e+(d-e) = d by omega] at agree
  rw [← Kernel.fetchEq u b e (d-e) (N-d) i o a k s kle (by omega),fetch,atCell,agree]
  simp only [unpackAt,show N-d+e+(d-e)+1 = N+1 by omega]

theorem covered (u b L : ℕ) : Covered u b L := by
  intro n v m a
  obtain ⟨x,rfl⟩ := masksEquiv.surjective m
  obtain ⟨y,rfl⟩ := masksEquiv.surjective a
  rw [RapidRank.gatheredEq]
  simp only [poly,one_pow,mul_one]
  apply sum_le_sum
  intro k _
  rw [RapidRank.freeAtEq,← natTotal]
  exact single_le_sum (f:=fun d => natCode u b k n x v d 1)
    (fun _ _ => Nat.zero_le _) (mem_univ y)

theorem combined {A : Deck} {N u b d k s : ℕ} (i o : Bool)
    (h : Agrees A N u b) (hk : k+d ≤ N) (hs : s ≤ k+d) :
    read N k s (boundPair u b N d i o).1 (boundPair u b N d i o).2 =
      Sparse.Blend.combine A N k d i o s :=
  boundPair_eq A N u b d k s i o (rows h) (fun R T => lifted u b R T _)
    (fun R T => thin u b R T _) (covered u b _) hk hs

#print axioms combined

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather
