import Uniform2754IncompleteForestSupport
import Uniform2754IncompleteForestReplayChord
import Uniform2754IncompleteForestMark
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
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem

open Forest

theorem markerBetween {b r : ℕ} (hb : b ≤ 10) (lo : 2 ≤ r) (hi : r ≤ 28)
    (q t L c : ℕ) :
    let gap := (gapLimit q (t+11+Secondary.height t L) : ℤ) / size (Secondary.height t L-b)
    let l := lowerNode r
    let u := upperNode r
    Between (r*(u-l)) (8*(r-1)-r*l) (markerBill Terminal.grid q t L c b r)
      (nodeBill L b c r gap l) (nodeBill L b c r gap u) := by
  have lt : 8*(r-1)-r*lowerNode r < r*(upperNode r-lowerNode r) := by
    unfold upperNode lowerNode
    split_ifs <;> norm_num <;> omega
  dsimp only [markerBill,nodeBill]
  apply replayBetween lt
  intro i h
  exact markBetween lo hi i.1 (lt_of_lt_of_le ((slotsMem i).mp h).1 hb)


def markerGap (q t L b : ℕ) :=
  (gapLimit q (t+11+Secondary.height t L) : ℤ) / size (Secondary.height t L-b)

theorem markerChord {b r : ℕ} (hb : b ≤ 10) (lo : 2 ≤ r) (hi : r ≤ 28)
    (q t L c : ℕ) (bill : ℕ → ℚ≥0)
    (low : nodeBill L b c r (markerGap q t L b) (lowerNode r) ≤ bill (lowerNode r))
    (high : nodeBill L b c r (markerGap q t L b) (upperNode r) ≤ bill (upperNode r)) :
    markerBill Terminal.grid q t L c b r ≤ (chord Terminal.grid r bill : ℚ) := by
  have h := markerBetween hb lo hi q t L c
  let a : ℚ≥0 := ⟨markerBill Terminal.grid q t L c b r,h.left⟩
  let x : ℚ≥0 := ⟨nodeBill L b c r (markerGap q t L b) (lowerNode r),h.low⟩
  let y : ℚ≥0 := ⟨nodeBill L b c r (markerGap q t L b) (upperNode r),h.high⟩
  have hx : x ≤ bill (lowerNode r) := NNRat.coe_le_coe.mp low
  have hy : y ≤ bill (upperNode r) := NNRat.coe_le_coe.mp high
  let k := 8*(r-1)-r*lowerNode r
  let d := r*(upperNode r-lowerNode r)
  have lt : k < d := by
    unfold k d upperNode lowerNode
    split_ifs <;> norm_num <;> omega
  have hp : a ^ d ≤ x ^ (d-k) * y ^ k := by
    apply NNRat.coe_le_coe.mp
    rw [NNRat.cast_pow,NNRat.cast_mul,NNRat.cast_pow,NNRat.cast_pow]
    exact h.bound
  change (a : ℚ) ≤ _
  apply NNRat.coe_le_coe.mpr
  rw [chord,if_neg (by omega : r ≠ 0),if_neg (by omega : r ≠ 1)]
  change a ≤ if k = 0 then bill (lowerNode r) else
    Terminal.grid.up d (bill (lowerNode r) ^ (d-k) * bill (upperNode r) ^ k)
  split
  · rename_i eq
    apply le_trans _ hx
    apply le_of_pow_le_pow_left₀ (by omega : d ≠ 0) (by positivity)
    simpa only [eq,Nat.sub_zero,pow_zero,mul_one] using hp
  apply le_of_pow_le_pow_left₀ (by omega : d ≠ 0) (by positivity)
  exact hp.trans ((mul_le_mul (pow_le_pow_left₀ (by positivity) hx _)
    (pow_le_pow_left₀ (by positivity) hy _) (by positivity) (by positivity)).trans
    (Terminal.grid.sound d _ (by omega)))


def MarkerChecks (q t L c b : ℕ) (v : Term t) :=
  nodeBill L b c 0 (markerGap q t L b) 4 ≤ (v.marks 0 : ℚ) ∧
  ∀ r ≤ c, 2 ≤ r → Required v r → ∃ bill : ℕ → ℚ≥0,
    nodeBill L b c r (markerGap q t L b) (lowerNode r) ≤ (bill (lowerNode r) : ℚ) ∧
    nodeBill L b c r (markerGap q t L b) (upperNode r) ≤ (bill (upperNode r) : ℚ) ∧
    chord Terminal.grid r bill ≤ v.marks r

theorem markerPrice {b c r : ℕ} {v : Term t} (hb : b ≤ 10) (hq : q ≤ 28)
    (check : MarkerChecks q t L c b v) (hr : r ≤ q) (req : Required v r) :
    markerBill Terminal.grid q t L c b r ≤ (v.marks r : ℚ) := by
  by_cases outside : c < r
  · rw [markerBill,outsideReplay _ _ _ _ _ _ _ _ _ outside]
    positivity
  by_cases zero : r = 0
  · subst r
    exact le_trans (le_of_eq (constantReplay _ _ _ _ _ _ _ _ _)) check.1
  have lo : 2 ≤ r := by
    unfold Required at req
    split at req <;> omega
  obtain ⟨bill,a,b',pay⟩ := check.2 r (le_of_not_gt outside) lo req
  exact (markerChord hb lo (hr.trans hq) q t L c bill a b').trans (NNRat.coe_le_coe.mpr pay)

#print axioms markerPrice
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
