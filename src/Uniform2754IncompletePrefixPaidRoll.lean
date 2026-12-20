import Uniform2754IncompletePrefixPremium
import Uniform2754IncompletePrefixWeighted
import Uniform2754IncompletePrefixUnused
import Uniform2754IncompletePrefixLayoutRates
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem
theorem paidRoll (D : Ledger q) (M : ℕ → ℚ≥0) (p : ℚ≥0) (hp : 0 < p)
    (stored : ∀ m ≤ q, D.moment m ≤ M m) (d : ↥(Layout.catalog j k L q))
    (s : Finset Spot) (c : ℕ) (enough : c ≤ s.card) :
    ((p:ℚ)^c * D.moment (plain d).old.length) * columns (flat d) s ≤
      ((premium M q c p : ℚ) * (p:ℚ)^(plain d).old.length) *
        Extra.roll (p:ℚ) (flat d) (plain d).old s := by
  let ys := (plain d).old
  have card : (unused univ ys).card = q-ys.length := by
    unfold ys
    rw [Source.unusedOld,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      Source.old,nameLength]
  have hw := mul_nonneg (show 0 ≤ (p:ℚ)^c by positivity) (D.momentNN ys.length)
  have base (b : Finset Spot) (_ : b ⊆ s) (h : c ≤ ys.length+b.card) :
      ((p:ℚ)^c * D.moment ys.length) * restrictedBill (flat d) (unused univ ys) b ≤
        ((premium M q c p : ℚ) * (p:ℚ)^ys.length) * (p:ℚ)^b.card := by
    have price (i : Fin q) (hi : i ∈ unused univ ys) (z : Spot) (_ : z ∈ b) :
        flat d i z = 1/2048 := by
      unfold ys Source.old at hi
      rw [flat,Source.rate,if_neg ((unusedMem _ _ _).mp hi).2]
    have lim := fallingBound _ _ price
    rw [card] at lim
    exact (mul_le_mul_of_nonneg_left lim hw).trans (D.premiumPad M p hp stored _ _ _ h)
  have lim := weightedRoll (flatNN d) hw univ s ys (c := c) (d := ys.length) (by omega) base
  simpa [restrictedBill,choices,fee,columns,ys] using lim

#print axioms paidRoll
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
