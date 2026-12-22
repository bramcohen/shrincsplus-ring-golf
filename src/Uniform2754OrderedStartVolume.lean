import Uniform2754OrderedStartCollapse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 2600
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

open _root_.Uniform2754.OrderedStart.Pivot (excess excessNN baseNN extraNN)
attribute [local irreducible] family

def tickets (P : Ticket → Prop) : ℚ :=
  ((_root_.Uniform2754.OrderedStart.Pivot.pool P).card : ℚ)

theorem divideMass (hi : s ≤ 46) (P : Ticket → Prop) :
    Seeds.mass s P / 2^s = tickets P / 2^46 := by
  unfold Seeds.mass tickets
  rw [←div_mul_eq_div_div,←pow_add,Nat.sub_add_cancel hi]

namespace PhysicalRow

def spread (a : PhysicalRow k n j) (R : Finset (Fin n)) :=
  _root_.Uniform2754.OrderedStart.Pivot.base (censusDate j - (j+1)) ^ R.card *
    _root_.Uniform2754.OrderedStart.Pivot.factor (fun i =>
      _root_.Uniform2754.OrderedStart.Pivot.excess (censusDate j - (j+1)) (_root_.Uniform2754.OrderedStart.Pivot.depth a.xs i)) R

def size (a : PhysicalRow k n j) :=
  (tickets a.P / 2^46) * ∏ i, tickets (a.ownersAt i)

theorem sizeNN (a : PhysicalRow k n j) : 0 ≤ a.size :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
    (prod_nonneg fun _ _ => Nat.cast_nonneg _)

private theorem rearrange (a b c d e f g : ℚ) :
    (a * b * c / (d * e)) * (f * g) = a / e * (f * (b / d * g)) * c := by
  rw [div_mul_eq_div_div]
  ring

theorem chargeBound (a : PhysicalRow k n j) (hj : j < 26) (R : Finset (Fin n)) :
    a.charge R ≤ a.size * a.spread R := by
  let s := censusDate j
  have hs : s ≤ 46 := (window hj).2.1.trans (by decide)
  have active : ((∏ i ∈ R, Seeds.mass s (a.ownersAt i)) / ((2:ℚ)^s)^R.card) *
      ((2:ℚ)^46)^R.card = ∏ i ∈ R, tickets (a.ownersAt i) := by
    rw [←prod_const ((2:ℚ)^s),←prod_div_distrib,←prod_const ((2:ℚ)^46),←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [divideMass hs,div_mul_cancel₀ _ (by positivity)]
  have idle : inactive a.pools R ≤ ∏ i ∈ univ \ R, tickets (a.ownersAt i) := by
    apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    intro i _
    obtain ⟨f,p,h⟩ := a.complete
    exact Nat.cast_le.mpr (markedBound hj a.w a.y h a.past i).2.2
  have sp : 0 ≤ a.spread R :=
    mul_nonneg (pow_nonneg (_root_.Uniform2754.OrderedStart.Pivot.baseNN _) _) (add_nonneg zero_le_one (sum_nonneg fun _ h =>
      _root_.Uniform2754.OrderedStart.Pivot.extraNN (fun _ _ => _root_.Uniform2754.OrderedStart.Pivot.excessNN _ _)
        (mem_powerset.mp (mem_filter.mp h).1)))
  trans (Seeds.mass s a.P / 2^s) * (inactive a.pools R *
    (((∏ i ∈ R, Seeds.mass s (a.ownersAt i)) / ((2:ℚ)^s)^R.card) *
      ((2:ℚ)^46)^R.card)) * a.spread R
  · apply le_of_eq
    change ((Seeds.mass s a.P * ∏ i ∈ R, Seeds.mass s (a.ownersAt i)) *
      a.spread R / (((2:ℚ)^s)^R.card * 2^s)) *
      (inactive a.pools R * ((2:ℚ)^46)^R.card) = _
    exact rearrange ..
  rw [active,divideMass hs,size,←prod_sdiff (f:=fun i => tickets (a.ownersAt i)) (subset_univ R)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right idle (prod_nonneg fun _ _ => Nat.cast_nonneg _))
    (div_nonneg (Nat.cast_nonneg _) (by positivity))) sp

#print axioms chargeBound
end PhysicalRow
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
