import Uniform2754OrderedStartGeometry
import Uniform2754HighEndpointClassEightReview
import Uniform2754ChainOrderedProofLateSum
import Uniform2754ChainOrderedProofLateCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Direct Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Start

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Cover
open Reentry.Paired

namespace HighLoad

theorem unit (k : Fin 3) (n j : ℕ) (g : List Tile) (x : Ticket) :
    rest k n j g x ≤ 1 := by
  unfold _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.rest
  split
  next h =>
    have nn := probNN (markers k x j g)
    rcases nn.eq_or_lt with z|pos
    · rw [←z, div_zero]; norm_num
    exact (div_le_iff₀ pos).mpr (by rw [one_mul]; exact rawMass k x j h)
  norm_num

theorem markerBound {k : Fin 3} {n j : ℕ} {m : Fin 9}
    (lo : 10 ≤ j) (hi : j < 26) (small : m.val < 8) {c : ℕ}
    (count : (templates 11 (m.val+3)).card ≤ c) :
    commonPrice k n * piece k n j m ≤
      commonPrice k n * (Load.unitCap k * (classCharge n (m.val+3) * c)) := by
  apply mul_le_mul_of_nonneg_left _ (by unfold commonPrice Load.common; positivity)
  have one (g : List Tile) (_ : g ∈ filtered k n j m) : avg (rest k n j g) ≤ 1 := by
    rw [←avgConst (A:=Ticket) (1:ℚ)]
    exact avgMono (unit k n j g)
  refine (late_templates lo (by omega) small (fun _ => 1)
    (fun _ _ => zero_le_one) one).trans ?_
  rw [charge_sum,sum_const,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr count) (by unfold classCharge; positivity)) (Load.capPos _)

def cheap (n : ℕ) (m : Fin 9) :=
  (n = 72 ∧ m = 7) ∨ (n = 73 ∧ (m = 6 ∨ m = 7))

def cap (n : ℕ) (m : Fin 9) (c : ℕ) :=
  commonPrice 2 n * (Load.unitCap 2 * (classCharge n (m.val+3) * c))

theorem prices : cap 72 7 12932 ≤ 2/2^20 ∧ cap 73 6 3593 ≤ 2/2^20 ∧
    cap 73 7 12932 ≤ 2/2^20 := by decide +kernel

theorem countBound (m : ℕ) (small : m < 78) :
    (templates 11 m).card ≤ _root_.Uniform2754.EndCovers.coeff 0 m :=
  (Reentry.Uniform2754.HighSource.LateCount.Full.templatesZero m (by omega)).trans_eq
    (_root_.Uniform2754.EndCoverDP.Pack.dpAgrees_table 0 m (by decide) small)

theorem shortBill {n j : ℕ} {m : Fin 9} (lo : 10 ≤ j) (hi : j < 26) (e : cheap n m) :
    commonPrice 2 n * piece 2 n j m ≤ 2/2^20 := by
  have nine : (templates 11 9).card ≤ 3593 := (countBound 9 (by decide)).trans (by decide +kernel)
  have ten : (templates 11 10).card ≤ 12932 := (countBound 10 (by decide)).trans (by decide +kernel)
  rcases e with ⟨rfl,rfl⟩|⟨rfl,eq⟩
  · exact (markerBound lo hi (by decide : (7:Fin 9).val < 8) ten).trans prices.1
  rcases eq with rfl|rfl
  · exact (markerBound lo hi (by decide : (6:Fin 9).val < 8) nine).trans prices.2.1
  exact (markerBound lo hi (by decide : (7:Fin 9).val < 8) ten).trans prices.2.2


open _root_.Uniform2754.PriceBridge.Deep.Start (ticks)

theorem allocated (i : Fin 16) :
    ticks 2 72 (10+i.val) 7 = 2 ∧ ticks 2 73 (10+i.val) 6 = 2 ∧
      ticks 2 73 (10+i.val) 7 = 2 := by
  revert i
  decide +kernel

theorem cell {n j : ℕ} {m : Fin 9} (lo : 10 ≤ j) (hi : j < 26) (e : cheap n m) :
    commonPrice 2 n * piece 2 n j m ≤ (ticks 2 n j m : ℚ) / 2^20 := by
  have a := allocated ⟨j-10,by omega⟩
  dsimp only at a
  rw [show 10+(j-10)=j by omega] at a
  have eq : ticks 2 n j m = 2 := by
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩
    · exact a.1
    · exact a.2.1
    exact a.2.2
  rw [eq,Nat.cast_ofNat]
  exact shortBill lo hi e

theorem reduce (h : ∀ k n, Active k n → ∀ j, j < 26 → ∀ m, ¬tooShort k n j m →
    ¬(k = 2 ∧ 10 ≤ j ∧ cheap n m) →
    commonPrice k n * piece k n j m ≤ (ticks k n j m : ℚ) / 2^20) :
    StartBound startAllowance piece := by
  apply fromRemaining
  intro k n a j hj m good
  by_cases small : k = 2 ∧ 10 ≤ j ∧ cheap n m
  · obtain ⟨rfl,lo,e⟩ := small
    exact cell lo hj e
  exact h k n a j hj m good small

#print axioms reduce

end HighLoad

end Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
