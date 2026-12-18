import Uniform2754SmallBase
import Uniform2754SmallFinish
import Uniform2754ChainBinsPacked
import Uniform2754ChainGuardLast
namespace Uniform2754.Small.Packed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry Reentry.ChainBins Reentry.ChainBins.Group Reentry.Paired.ChainHistory
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

def Issued (low : Low) (n : ℕ) (v : Bank) :=
  ∀ u b, Width u → b<11 → test low n v u b = true

def endCheck (n : ℕ) (v : Bank) : Bool :=
  ([16,32,64] : List ℕ).all fun u => (List.range (n+1)).all fun k =>
    decide (v u 11 k = ChainGuard.seed k (n-k))

theorem denom_rate {u : ℕ} (hu : Width u) (b : ℕ) (hb : b<11) :
    0 < Packed.den u b ∧ rFee u b = (Packed.num u b:ℚ)/Packed.den u b := by
  have all : ∀ i : Fin 11, 0 < Packed.den u i ∧ rFee u i = (Packed.num u i:ℚ)/Packed.den u i := by
    rcases hu with rfl|rfl|rfl <;> decide +kernel
  exact all ⟨b,hb⟩

variable {low : Low} {n u b : ℕ} {v : Bank}
theorem data (ok : Issued low n v) (hu : Width u) :
    ScalarData n u (111/100) (bound v u) (radius low n v u) where
  hd := by norm_num
  rate b hb := by rw [(denom_rate hu b hb).2]; positivity
  pos _ _ _ _ := by unfold bound; positivity
  nz b _ k _ i := nonneg ..
  price b hb k hk j hj := by
    obtain ⟨hq,r⟩ := denom_rate hu b hb
    rw [r]
    exact price hq (show block n (Packed.num u b) (Packed.den u b)
      (hist low u b) (denominator u b) (v u b) (v u (b+1)) = true from ok u b hu hb) k hk j hj

theorem large (ok : Issued low n v) (hu : Width u) (hn : n ≤ 28)
    (hb : b<11) {k m : ℕ} (hk : k ≤ n) (hm : m ≤ n-k) (cut : 8 < k+m) :
    Spill.overflow u b (111/100) (bound v u (b+1)) k m ≤ radius low n v u b k m := by
  apply Spill.highBound (n:=n) (p:=Packed.num u b) (q:=Packed.den u b)
    (a:=hist low u b) (d:=denominator u b) (T:=v u b) (t:=v u (b+1))
    u b (ok u b hu hb) hn k hk m hm
  · rw [hist,if_neg (by omega)]
    rfl
  · rw [denominator,if_neg (by omega)]

variable {H : Type} [Fintype H] [DecidableEq H]
theorem guard (hu : Width u) (hn : Fintype.card H ≤ 28)
    (pass : endCheck (Fintype.card H) v = true) (g : H → Paired.Status) :
    tightPrice g false ≤ bound v u 11 (ChainBins.count g) *
      (111/100)^((cohort g .fresh).card+(cohort g .older).card) := by
  have hu' : u ∈ ([16,32,64] : List ℕ) := by simpa [Width] using hu
  unfold endCheck at pass
  have e := List.all_eq_true.mp pass u hu'
  have hk : ChainBins.count g ≤ Fintype.card H := card_le_univ _
  have ex := of_decide_eq_true (List.all_eq_true.mp e (ChainBins.count g)
    (List.mem_range.mpr (Nat.lt_succ_of_le hk)))
  rw [bound,ex]
  exact ChainGuard.seedLast hn g

#print axioms large
#print axioms data
#print axioms guard
end
end Uniform2754.Small.Packed
