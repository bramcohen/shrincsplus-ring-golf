import Uniform2754OrderedStartMix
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


namespace Seeds
attribute [local irreducible] family
open HighSource.Rolling Coins.Account.Colors Coins.Account.CarrierTapePaid
open Coins.Account.CarrierClose Coins.Account.CarrierSupply Coins.Account.CarrierRolled
open Coins.Account.CarrierAccept
variable {k : Fin 3} {j n q f : ℕ} {J : Type} [Fintype J]


open Seam.PhysicalSum


def normalized (s : ℕ) (d : Fin n → ℕ) (i : Fin n) : ℚ × ℚ :=
  (1,_root_.Uniform2754.OrderedStart.Pivot.base (s-d i))

theorem scaleMix (s : ℕ) (d : Fin n → ℕ) (A : Fin n → ℚ) (F : ℕ → ℚ) (r : ℕ) :
    Signed.mix (List.ofFn (rates s d A)) F r =
      (∏ i, A i) * Signed.mix (List.ofFn (normalized s d)) F r := by
  induction n generalizing r with
  | zero => simp [Signed.mix]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,Signed.mix,Signed.mix,Fin.prod_univ_succ]
    change A 0 * Signed.mix (List.ofFn (rates s (d ∘ Fin.succ) (A ∘ Fin.succ))) F r +
      A 0 * _root_.Uniform2754.OrderedStart.Pivot.base (s-d 0) *
        Signed.mix (List.ofFn (rates s (d ∘ Fin.succ) (A ∘ Fin.succ))) F (r+1) = _
    rw [ih,ih]
    simp only [show normalized s d 0 = ((1:ℚ),_root_.Uniform2754.OrderedStart.Pivot.base (s-d 0)) by rfl,
      show (fun i : Fin n => normalized s d i.succ) = normalized s (d ∘ Fin.succ) by rfl,Function.comp_apply]
    ring

def volume (P : Tape → Fin n → Ticket → Prop) (t : Tape) (i : Fin n) :=
  ((_root_.Uniform2754.OrderedStart.Pivot.pool (P t i)).card : ℚ)

/-- Retain the joint target-tape average of the product of owner
counts. In particular, ineligible target prefixes can use empty pools. -/
theorem joint (hj : j < 26) (y : Site) (k : Fin 3)
    (P : Tape → Fin n → Ticket → Prop) (d : Fin n → ℕ)
    (L : ℕ → Rolling.Step) (F : ℕ → ℚ)
    (cap : ∀ r ≤ n, degreeRate r (rawTable (censusDate j) L) ≤ F r) :
    rowRate (j+1) (censusDate j)
      (fun t i => density (censusDate j) (d i) (P t i))
      (fun t i => family k (j+1) (censusDate j) y (P t i)) L ≤
      avg (fun t => ∏ i, volume P t i) *
        Signed.mix (List.ofFn (normalized (censusDate j) d)) F 0 := by
  let s := censusDate j
  have hs : s ≤ 36 := (window hj).2.1
  unfold CarrierEncode.rowRate
  rw [show ∀ (g : Tape → ℚ) (z : ℚ), avg g * z = avg (fun t => g t * z) from
    fun g z => by unfold avg; rw [←sum_mul,div_mul_eq_mul_div]]
  apply avgMono
  intro t
  let D := fun i => density s (d i) (P t i)
  let S := fun i => family k (j+1) s y (P t i)
  have nn (i : Fin n) : 0 ≤ D i := mul_nonneg
    (div_nonneg (Nat.cast_nonneg _) (by positivity)) (_root_.Uniform2754.OrderedStart.Pivot.baseNN _)
  have ok : Rolling.ok (List.ofFn (rates s d (volume P t))) := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact ⟨Nat.cast_nonneg _,mul_nonneg (Nat.cast_nonneg _)
      (_root_.Uniform2754.OrderedStart.Pivot.baseNN _)⟩
  rw [←scaleMix]
  refine le_trans ?_ (Signed.mixLe _ ok 0
    (f:=fun i => degreeRate i (rawTable s L)) (fun i _ h => cap i (by simpa using h)))
  rw [←expandMix]
  refine expandedMono (r:=laneRates (j+1) s t D S) (rawTable s L)
    (fun p => mul_nonneg (Nat.cast_nonneg _) (rolledGood L s p))
    (fun i => ⟨Nat.cast_nonneg _,mul_nonneg (nn i) (by positivity)⟩) ?_
  intro i
  have rep : ∀ r ∈ S i, represented k (j+1) s y (P t i) r := fun _ h => memFamily.mp h
  constructor
  · exact Nat.cast_le.mpr ((card_le_card inter_subset_left).trans (sizeBound (by omega) rep))
  change density s (d i) (P t i) * 2^46 ≤ volume P t i * _root_.Uniform2754.OrderedStart.Pivot.base (s-d i)
  unfold density volume
  rw [mul_right_comm,div_mul_cancel₀ _ (by positivity)]

#print axioms Seeds.joint
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
