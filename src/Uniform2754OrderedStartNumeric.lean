import Uniform2754OrderedStartDegree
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

namespace PhysicalRow

def estimate (a : PhysicalRow k n j) (F : ℕ → ℚ) :=
  tickets a.P * (∏ i, tickets (a.ownersAt i)) *
    (∑ h ∈ range (n+1), a.coefficientAt h * F h) * a.codes.card

theorem estimateBound (a : PhysicalRow k n j) (hj : j < 26) (L : ℕ → Rolling.Step)
    (F : ℕ → ℚ) (cap : ∀ h ≤ n, degreeRate h (rawTable (censusDate j) L) ≤ F h) :
    a.totalFee L * Fintype.card Tape * a.codes.card ≤ a.estimate F := by
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right (a.totalCap hj L F cap) (Nat.cast_nonneg _)).trans_eq ?_
  have eq : (Fintype.card Tape : ℚ) = 2^46 := by norm_num [Tape]
  rw [eq,size,mul_right_comm,mul_right_comm _ _ ((2:ℚ)^46),div_mul_cancel₀ _ (by positivity)]

theorem numeric {J : Type} [Fintype J] (hn : 0 < n) (hj : j < 26) (m : Fin 9)
    (rows : J → PhysicalRow k n j)
    (cover : ∀ b x, completeClass j (span j) (span_le j) m k n b x →
      ∃ i, (rows i).covers b x)
    (wave : WaveCap n q f) (g : ℕ) (M : Policies)
    (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (budget : ∀ d ∈ datesFrom (censusDate j), CarrierSupply.BinBound (n:=n) g q f d M (W d))
    (F : ℕ → ℚ) (cap : ∀ h ≤ n, degreeRate h
      (rawTable (censusDate j) (fun d => (binTable n (W d)).step d)) ≤ F h) :
    piece k n j m ≤ Load.unitCap k *
      ((∑ i, (rows i).estimate F) / Fintype.card Ticket) / Fintype.card (Bucket n) := by
  refine (price hn hj m rows cover wave g M W budget).trans ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun i _ => (rows i).estimateBound hj _ F cap

theorem codedNumeric {J : Type} [Fintype J] (hn : 0 < n) (hj : j < 26) (m : Fin 9)
    (rows : J → PhysicalRow k n j)
    (cover : ∀ b x, completeClass j (span j) (span_le j) m k n b x →
      ∃ i, (rows i).coded b x)
    (wave : WaveCap n q f) (g : ℕ) (M : Policies)
    (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (budget : ∀ d ∈ datesFrom (censusDate j), CarrierSupply.BinBound (n:=n) g q f d M (W d))
    (F : ℕ → ℚ) (cap : ∀ h ≤ n, degreeRate h
      (rawTable (censusDate j) (fun d => (binTable n (W d)).step d)) ≤ F h) :
    piece k n j m ≤ Load.unitCap k *
      ((∑ i, (rows i).estimate F) / Fintype.card Ticket) / Fintype.card (Bucket n) := by
  refine (codedPrice hn hj m rows cover wave g M W budget).trans ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun i _ => (rows i).estimateBound hj _ F cap

#print axioms numeric
#print axioms codedNumeric
end PhysicalRow
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
