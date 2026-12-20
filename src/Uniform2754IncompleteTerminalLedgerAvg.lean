import Uniform2754IncompleteTerminalLedgerMasks
import Uniform2754IncompleteTerminalDraw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteRows (Roots)
variable {R : Roots} {a B : ℕ} {S U : Finset (Fin n)} {bs : List Bool} {c : Ledger n}

theorem maskLeft {H : Type} [Fintype H] [DecidableEq H] (v : ℚ) (F : MaskRow H → ℚ) :
    maskMean (fun m => v * F m) = v * maskMean F := by
  rw [mul_comm,←maskScale]
  exact congrArg maskMean (funext fun _ => mul_comm ..)

namespace Ledger

structure GuardOK (c : Ledger n) (B : ℕ) (S : Finset (Fin n)) : Prop where
  sep : Disjoint c.survivors (c.freshSet B S)
  small : (c.freshSet B S).card ≤ 4
  inc : c.survivors ∪ c.freshSet B S ⊆ S

def draw (c : Ledger n) (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool)
    (S U : Finset (Fin n)) (z : EndRow S) :=
  drawTotal p B bs c.survivors (c.freshSet B S) (c.freshSet B S ∩ U) z

def charge (c : Ledger n) (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool)
    (S U : Finset (Fin n)) (m l : MaskRow S) (z : EndRow S) :=
  Masks.ind (c.matchFirst B m) * (Masks.ind (c.matchLast l) *
    (c.staticFee p B U * c.draw p B bs S U z))

theorem averageLe (ok : Rates R) (ha : a ≤ 8) (branch : B = 36 ∨ B = 40)
    (hr : U.Nonempty → 2 ≤ U.card ∧ U.card ≤ 28) (h : c.Valid B bs S U)
    (g : c.GuardOK B S) :
    let p := rates R a U.card 0
    maskMean (fun m => maskMean (fun l => avg (c.charge p B bs S U m l))) ≤
      c.total p B S U := by
  intro p
  have one : 0 ≤ c.firstPrice B := by
    unfold firstPrice
    split
    · exact sum_nonneg fun _ _ => mul_nonneg (by positivity)
        (prod_nonneg fun _ _ => by positivity)
    exact zero_le_one
  have two : 0 ≤ c.lastPrice := by
    unfold lastPrice maskPrice comparisonPrice
    exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)
  have rate : (c.freshSet B S ∩ U).Nonempty → 2 ≤ U.card ∧ U.card ≤ 28 :=
    fun e => hr (e.mono inter_subset_right)
  unfold charge
  simp only [avgTimes,maskLeft,maskScale,h.firstMean,h.lastMean branch,totalEq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (drawBound (B:=B) (s:=S) ok ha (by omega) rate bs g.sep inter_subset_left g.small g.inc)
    (c.staticNN p B U)) two) one

#print axioms averageLe
end Ledger
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
