import Uniform2754OrderedStartExactSet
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

theorem reserveAt (N B s : ℕ) (p : Lane) (h : Bool)
    (same : p = .centered ↔ h = true) :
    Account.reserve N (siteAccount B s (2^46) h) s p =
      if p = .none then (N : ℚ) else 2^46 := by
  cases h with
  | true =>
    have e := same.mpr rfl
    subst p
    have no : Account.far (.ordinary (.center (2^46))) (Account.earliest s .centered) = false := by
      apply Bool.eq_false_iff.mpr
      intro k
      exact Account.due k
    simp only [siteAccount,if_true,reduceCtorEq,if_false,Account.reserve,Account.price,
      no,Bool.false_eq_true,Account.fee,Credit.fee]
  | false =>
    by_cases e : p = .none
    · subst p
      simp [siteAccount,Account.reserve,Account.settle]
    have no : Account.far (.ordinary .fresh) (Account.earliest s p) = false := by
      apply Bool.eq_false_iff.mpr
      intro k
      exact Account.due k
    simp [siteAccount,Account.reserve,e,Account.price,no,Account.fee,Credit.fee]

namespace PhysicalRow

def charge (a : PhysicalRow k n j) (R : Finset (Fin n)) :=
  jointRate k (censusDate j) j a.P a.H a.w a.xs R *
    (inactive a.pools R * ((2:ℚ)^46)^R.card)

theorem openEq (a : PhysicalRow k n j) (b : Lanes n) (h : Fin n → Bool)
    (m : b ∈ startSet h) :
    opening k (censusDate j) j a.P a.H a.w a.xs a.pools h b = a.charge (occupied b) := by
  unfold opening charge
  congr 1
  unfold inactive
  rw [←prod_const,←prod_sdiff (f:=fun i => Account.reserve (a.pools i).card
    (initialAccounts (j+1) (censusDate j) h i) (censusDate j) (b i)) (subset_univ (occupied b))]
  congr 1
  · apply prod_congr rfl
    intro i hi
    have eq : b i = .none := by simpa [occupied] using (mem_sdiff.mp hi).2
    rw [initialAccounts,reserveAt _ _ _ _ _ ((mem_filter.mp m).2 i),if_pos eq]
  apply prod_congr rfl
  intro i hi
  rw [initialAccounts,reserveAt _ _ _ _ _ ((mem_filter.mp m).2 i),if_neg (mem_filter.mp hi).2]

theorem bySet (a : PhysicalRow k n j) (L : ℕ → Rolling.Step) :
    a.totalFee L = ∑ R : Finset (Fin n), a.charge R *
      degreeRate R.card (rawTable (censusDate j) L) := by
  let s := censusDate j
  let Y := rawTable s L
  trans ∑ b ∈ states n, a.charge (occupied b) * Y (Account.census b)
  · rw [←sum_fiberwise (s:=states n) (g:=CarrierEncode.flags)]
    apply sum_congr rfl
    intro h _
    rw [←startFiber]
    apply sum_congr rfl
    intro b hb
    rw [openEq a b h hb]
    rfl
  rw [←sum_fiberwise (s:=states n) (g:=occupied)]
  apply sum_congr rfl
  intro R _
  rw [←exactSet,mul_sum]
  exact sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]

#print axioms bySet
end PhysicalRow
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
