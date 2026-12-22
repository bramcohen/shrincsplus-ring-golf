import Uniform2754ChainPrefixProofMatRow
import Uniform2754ChainLateProofSatTailRaw
import Uniform2754ChainLateProofSatChannelBand
import Uniform2754LateProductRateFoldRead
import Uniform2754LateProductRateBoxEq

/-! Extract only the individual channels needed at the last two blocks.
The wider column can be truncated because all retained coefficients fit. -/
namespace Uniform2754.LateProduct.Fast.Tail
open Short2755.Primary.RootGame.Alias29.Reentry
open Paired Forest.Single.Prefix Mixed.Kernel
open Fold (R B)
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

private theorem same (u b : ℕ) (h : 8 ≤ b) :
    Raw.matrix u b = Raw.matrix 16 8 := by
  have he : Alias29.PairLite.starts u b = Alias29.PairLite.starts 16 8 := by
    unfold Alias29.PairLite.starts
    split_ifs <;> omega
  have hc : Alias29.FastRows.cap b = Alias29.FastRows.cap 8 := by
    unfold Alias29.FastRows.cap
    split_ifs <;> omega
  have hr : Alias29.FastRows.radix b = Alias29.FastRows.radix 8 := by
    unfold Alias29.FastRows.radix
    split_ifs <;> omega
  have hw : Alias29.FastRows.lookup b = Alias29.FastRows.lookup 8 := by
    rw [Alias29.FastRows.lookup, if_neg (show b ≠ 0 by omega),
      if_neg (show b ≠ 1 by omega), if_neg (by omega : ¬b < 8)]
    rfl
  have hm : Alias29.FastEnd.fastMass b = Alias29.FastEnd.fastMass 8 := by
    funext x y z w
    simp only [Alias29.FastEnd.fastMass, Alias29.FastEnd.projChunk, Alias29.FastEnd.projectAll,
      hw, hc, hr]
  have hn : Alias29.FastRows.cnt b = Alias29.FastRows.cnt 8 := by
    funext x y z w
    simp only [Alias29.FastRows.cnt, Alias29.FastRows.chunk, Alias29.FastRows.packed, hw, hr]
  have ht : Alias29.PairLite.calcTerm u b = Alias29.PairLite.calcTerm 16 8 := by
    funext k n v r m x y z w
    simp only [Alias29.PairLite.calcTerm, Alias29.PairLite.offer0, Alias29.PairLite.offer1,
      Alias29.PairLite.offer2, Alias29.PairLite.offer3, Alias29.PairLite.reserve,
      Alias29.PairLite.center, he, hc, hr, hn]
  have hg : Alias29.PairLite.gathered u b = Alias29.PairLite.gathered 16 8 := by
    funext n v r t L m d
    have free : Alias29.PairLite.freeAt u b 0 n v r m = Alias29.PairLite.freeAt 16 8 0 n v r m := by
      unfold Alias29.PairLite.freeAt
      rw [hr, ht, hc]
    have orient : Alias29.PairLite.calcOrient b d = Alias29.PairLite.calcOrient 8 d := by
      funext x y z w
      unfold Alias29.PairLite.calcOrient
      rw [hc]
    have cost : Alias29.PairLite.totalCost b = Alias29.PairLite.totalCost 8 := by
      funext G
      unfold Alias29.PairLite.totalCost
      rw [hm]
    have ctr : Alias29.PairLite.center b = Alias29.PairLite.center 8 := by
      funext u x y z w
      simp only [Alias29.PairLite.center,hc,hn]
    unfold Alias29.PairLite.gathered Alias29.PairLite.summed
    rw [free,cost,orient,ht,ctr]
  funext e l r t L i o a
  simp only [Raw.matrix, Raw.quoted, hg]

private theorem truncate {e l t : ℕ} {i o : Bool} (h : e+l ≤ 10) (ht : t < 3) :
    Box.eval 16 8 e l i o t % B^(11-(e+l)) = Raw.matrix 16 8 e l R B (10-(e+l)) i o t := by
  let tag : Fin 3 := ⟨t,ht⟩
  rw [Box.eval_eq, Fold.eval_raw, Nat.mod_mod_of_dvd _ (pow_dvd_pow B (by omega)),
    Fold.matrix_poly 16 8 e l (28-e) i o tag, Fold.matrix_poly 16 8 e l (10-(e+l)) i o tag,
    show 11-(e+l) = 10-(e+l)+1 by omega,
    show 28-e+1 = (10-(e+l)+1)+(18+l) by omega]
  apply Fold.cut
  apply RapidRank.polyBound
  intro k hk
  rw [← Mixed.Kernel.channelPoly]
  have small := RapidRank.channel_bound10 (u := 16) (b := 8) (e := e) (l := l) (k := k)
    (by omega) i o tag
  rw [← Mixed.Kernel.channelPoly] at small
  apply (RapidRank.polyDigits _ R _ small).trans_le
  exact Nat.pow_le_pow_right (by unfold R; positivity) (by
    simp only [populationSize, lanes, if_true, Bool.false_eq_true, if_false]
    omega)

theorem read {u b e l k s : ℕ} {i o : Bool} {A : Line} (ok : Valid e A)
    (hb : 8 ≤ b) (h : k+e+l ≤ 10) (hs : s ≤ k+e+l) (t : Fin 3) :
    Raw.readRate (R,A l i o t.val) k s = Mixed.Kernel.channel u b k (lanes e l) i o s t := by
  have q := ok i t.val t.isLt
  rw [test, Bool.and_eq_true] at q
  have row : A l i o t.val = Box.eval 16 8 e l i o t.val % B^(11-(e+l)) := by
    have hl : l ∈ List.range (11-e) := List.mem_range.mpr (by omega)
    cases o
    · exact of_decide_eq_true (List.all_eq_true.mp q.1 l hl)
    · exact of_decide_eq_true (List.all_eq_true.mp q.2 l hl)
  rw [row, truncate (by omega) t.isLt, ← same u b hb]
  let L := 10-(e+l)
  have pos : 1 ≤ R := by decide
  have small (j : ℕ) (hj : j ≤ L) :
      Mixed.Kernel.channelEval u b j (lanes e l) i o t 1 < R :=
    RapidRank.channel_bound10 (by unfold L at hj; omega) i o t
  have eq := matrixRead u b e l R B L i o t k (by unfold L; omega) pos
    (Nat.pow_le_pow_right pos (by unfold L; omega)) small
  have z := (congrArg (fun x => Alias29.Radix.unpack R x s) eq).trans
    (readChannel u b k (lanes e l) i o t R s (small k (by unfold L; omega)) (Nat.lt_succ_of_le hs))
  simp only [unpackAt] at z
  exact z

#print axioms read
end Uniform2754.LateProduct.Fast.Tail
