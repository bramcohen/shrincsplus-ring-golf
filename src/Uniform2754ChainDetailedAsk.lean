import Uniform2754ChainDetailedUnits
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]

open ChainActive

theorem askPlain (blob : Full.Blob) (p : S) (q u b : ℕ) (s : Mix.State)
    (i t l : ℕ) (high : Bool) (h : l ≠ 1) :
    ask blob p q u b s i t l false high =
      (Full.role blob p q u b s i t l 0 high:ℚ)/norm b s.k (t+l) := by
  simp only [ask,Full.amount,h,if_false,Group.hFee,Group.spikeH,decide_eq_true_eq,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Bool.false_eq_true]
  field_simp

theorem askWarm (blob : Full.Blob) (p : S) (q u b : ℕ) (s : Mix.State)
    (i : ℕ) (high : Bool) :
    ask blob p q u b s i 1 0 true high =
      (Full.role blob p q u b s i 1 0 1 high:ℚ)/norm b s.k 1 := by
  simp only [ask,Full.amount,if_true,Nat.cast_mul,Nat.cast_ofNat,pow_zero,div_one,Nat.add_zero]
  field_simp

theorem askHot (blob : Full.Blob) (p : S) (q u b : ℕ) (s : Mix.State)
    (i t : ℕ) (d : Fin 4) (high : Bool) :
    let f := fun r => (Full.role blob p q u b s i t 1 r high:ℚ)/norm b s.k (t+1)
    combine d (f 1) (f 2) (f 5) (f 6) / 4 ≤ ask blob p q u b s i t 1 false high := by
  simp only [ask,Full.amount,Group.hFee,Group.spikeH,decide_true,Bool.false_eq_true,if_false,if_true,
    one_pow,div_one]
  apply combineCap d _ _ _ _ _ _
  ring

theorem combineBlend (d : Fin 4) (m w : ℕ) (f : ℕ → Bool → ℚ) :
    let g := fun r => Small.blend m w (f r false) (f r true)
    let z := fun h => combine d (f 1 h) (f 2 h) (f 5 h) (f 6 h) / 4
    combine d (g 1) (g 2) (g 5) (g 6) / 4 = Small.blend m w (z false) (z true) := by
  by_cases e : m=0
  · simp [Small.blend,e]
  fin_cases d <;> simp [ChainActive.combine,Small.blend,e] <;> ring

theorem computed (blob : Full.Blob) (p : S) (q u b : ℕ) (v : Kind → ℕ)
    (t l i r : ℕ) (hb : b < 11) (ok : loaded blob p q u b (End.asState v) t l r) :
    let f := fun high => (Full.role blob p q u b (End.asState v) i t l r high:ℚ)/
      norm b (v .center) (t+l)
    ChainActive.bill b (v .center) t l v (carrier p q u b) i
      (matrixAt blob u b (v .center) (t+l) r) =
      Small.blend (span q b (End.asState v) t l) (v .fresh-l) (f false) (f true) := by
  dsimp only
  rw [roleLine blob p q u b v t l i r hb ok]
  simp only [matrixAt,Full.bill_eq,norm]

#print axioms computed
end
end Uniform2754.ChainDetailed
