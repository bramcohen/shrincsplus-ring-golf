import Uniform2754OrderedStartVolume
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Forest.Physical.Start
open Coins Coins.Account Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths Coins.Account.CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open HighSource.Return.OrbitBill

open _root_.Short2755.Primary.RootGame.Alias29 (Site)

open _root_.Uniform2754.OrderedStart.Pivot (prior depth seenExposure bounded)

namespace Seeds

variable {k : Fin 3} {d s : ℕ} {P : Ticket → Prop} {T : Finset Seed}


variable {B : ℕ} {y : Site}


variable {n j : ℕ} {b : Bucket n} {x : Ticket} {vs : Fin n → Role}



open Wide.Repair.Hybrid Coins.Account.CarrierTapePaid

variable {bs : List ℕ} {g : ℕ} {K T : Finset (Fin n)} {v : DrawRanks n}
    {S : Fin n → Finset Seed} {t : Tape} {q f : ℕ} {R : Ranks (Fin n)}
    {M : Policies} {u : Archive n} {flags : Fin n → Bool}

open HighSource.Rolling Coins.Account.Colors Coins.Account.CarrierClose
open Coins.Account.CarrierSupply Coins.Account.CarrierRolled Coins.Account.CarrierAccept

theorem degreeNN (h : ℕ) (Y : Rolling.Table) (pos : Rolling.good Y) :
    0 ≤ degreeRate h Y := by
  induction h generalizing Y with
  | zero => exact pos _
  | succ h ih => exact ih (rise Y) (fun _ => sum_nonneg fun _ _ => pos _)

namespace PhysicalRow
open _root_.Uniform2754.OrderedStart.Pivot (excess excessNN baseNN corrections slot liveSlot)

def coefficientAt (a : PhysicalRow k n j) (h : ℕ) :=
  let D := censusDate j - (j+1)
  _root_.Uniform2754.OrderedStart.Pivot.base D ^ h *
    ((n.choose h : ℚ) + _root_.Uniform2754.OrderedStart.Pivot.corrections n h a.xs.toFinset (fun z => _root_.Uniform2754.OrderedStart.Pivot.excess D z.i))

theorem spreadSum (a : PhysicalRow k n j) (h : ℕ) :
    ∑ R ∈ (univ : Finset (Fin n)).powersetCard h, a.spread R ≤ a.coefficientAt h := by
  let D := censusDate j - (j+1)
  let Q := (univ : Finset (Fin n))
  have live (i : Fin n) (_ : i ∈ Q)
      (ne : _root_.Uniform2754.OrderedStart.Pivot.excess D (_root_.Uniform2754.OrderedStart.Pivot.depth a.xs i) ≠ 0) :
      _root_.Uniform2754.OrderedStart.Pivot.slot a.xs i ∈ a.xs.toFinset ∧ (_root_.Uniform2754.OrderedStart.Pivot.slot a.xs i).key = i ∧
        _root_.Uniform2754.OrderedStart.Pivot.excess D (_root_.Uniform2754.OrderedStart.Pivot.slot a.xs i).i =
          _root_.Uniform2754.OrderedStart.Pivot.excess D (_root_.Uniform2754.OrderedStart.Pivot.depth a.xs i) := by
    have pos : 0 < _root_.Uniform2754.OrderedStart.Pivot.depth a.xs i := by
      by_contra! neg
      exact ne (by simp [_root_.Uniform2754.OrderedStart.Pivot.excess,show min D 11 +
        _root_.Uniform2754.OrderedStart.Pivot.depth a.xs i - D = 0 by omega])
    obtain ⟨m,o,d⟩ := _root_.Uniform2754.OrderedStart.Pivot.liveSlot i pos
    exact ⟨m,o,congrArg (_root_.Uniform2754.OrderedStart.Pivot.excess D) d⟩
  have bound := _root_.Uniform2754.OrderedStart.Pivot.marked Q a.xs.toFinset h
    (fun i => _root_.Uniform2754.OrderedStart.Pivot.excess D (_root_.Uniform2754.OrderedStart.Pivot.depth a.xs i))
    (fun z => _root_.Uniform2754.OrderedStart.Pivot.excess D z.i) (fun _ _ => _root_.Uniform2754.OrderedStart.Pivot.excessNN _ _) (_root_.Uniform2754.OrderedStart.Pivot.slot a.xs) Cover.Mark.key live
  rw [show Q.card = n by simp [Q]] at bound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (pow_nonneg (_root_.Uniform2754.OrderedStart.Pivot.baseNN D) h))
  rw [mul_sum]
  apply sum_le_sum
  intro R hr
  unfold spread
  rw [(mem_powersetCard.mp hr).2]

theorem chargeSum (a : PhysicalRow k n j) (hj : j < 26) (h : ℕ) :
    ∑ R ∈ (univ : Finset (Fin n)).powersetCard h, a.charge R ≤ a.size * a.coefficientAt h := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.spreadSum h) a.sizeNN)
  rw [mul_sum]
  exact sum_le_sum fun R _ => a.chargeBound hj R

theorem totalCap (a : PhysicalRow k n j) (hj : j < 26) (L : ℕ → Rolling.Step) (F : ℕ → ℚ)
    (cap : ∀ h ≤ n, degreeRate h (rawTable (censusDate j) L) ≤ F h) :
    a.totalFee L ≤ a.size * ∑ h ∈ range (n+1), a.coefficientAt h * F h := by
  have map (R : Finset (Fin n)) (_ : R ∈ univ) : R.card ∈ range (n+1) := by
    exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ R))
  rw [bySet,←sum_fiberwise_of_maps_to map,mul_sum]
  apply sum_le_sum
  intro h hh
  have eq : univ.filter (fun R : Finset (Fin n) => R.card = h) =
      (univ : Finset (Fin n)).powersetCard h := by
    ext R
    simp [mem_powersetCard]
  rw [eq,←mul_assoc]
  have nn : 0 ≤ ∑ R ∈ (univ : Finset (Fin n)).powersetCard h, a.charge R :=
    sum_nonneg fun R _ => mul_nonneg (jointRateNN ..)
      (mul_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))
  have dn := degreeNN h (rawTable (censusDate j) L)
    (fun p => mul_nonneg (Nat.cast_nonneg _) (rolledGood L _ p))
  refine le_trans ?_ (mul_le_mul (a.chargeSum hj h) (cap h (Nat.le_of_lt_succ (mem_range.mp hh)))
    dn (nn.trans (a.chargeSum hj h)))
  rw [sum_mul]
  exact sum_le_sum fun R hr => by rw [(mem_powersetCard.mp hr).2]

#print axioms totalCap
end PhysicalRow
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
