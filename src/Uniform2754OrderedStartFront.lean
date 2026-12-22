import Uniform2754CompleteFrontCount
import Uniform2754OrderedStartRoutes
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

/-- First rank-word boundary at least ten steps after the initial child. -/
def censusDate (j : ℕ) := 4 * ((j+14)/4)

theorem window {j : ℕ} (hj : j < 26) :
    censusDate j % 4 = 0 ∧ censusDate j ≤ 36 ∧
      j+1+10 ≤ censusDate j ∧ censusDate j ≤ j+1+13 := by
  unfold censusDate
  omega

/-- At the aligned boundary, it suffices to cover physical marker lists
and pay the rolling suffix price of the covering rows. -/
theorem frontRows {n j q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
    (hj : j < 26) (m : Fin 9)
    (S : J → Tape → Fin n → Finset Seed)
    (H : J → Fin n → Bool) (O : J → Finset (PrefixCode n)) (rate : J → ℚ)
    (cover : ∀ (b : Bucket n) (x : Ticket) (xs : List (Cover.Mark (Fin n))),
      Reentry.deepAt j k n b x →
      Cover.Complete (firstFrame k x j) (Event.tapes k b) (j+1) 11 xs →
      3 ≤ xs.length → classOf xs.length = m → HighSource.shape k (Event.path k x) j xs b →
      ∀ vs, (∀ i, firstContact k (j+1) x (b i) (vs i)) →
        ∃ a, frontFits (j+1) (censusDate j) (S a) (H a) (O a) (b,x) vs)
    (bill : ∀ a, wholeMean' (S a) (fun r => Masks.ind
      (allEvent univ (censusDate j) (j+1) q f (datesFrom (censusDate j)) (H a) r)) ≤ rate a) :
    piece k n j m ≤ Load.unitCap k *
      ((∑ a, rate a * Fintype.card Tape * (O a).card) / Fintype.card Ticket) /
        Fintype.card (Bucket n) := by
  obtain ⟨h4,hs,lo,_⟩ := window hj
  refine frontPrice (j:=j) (B:=j+1) h4 hs (by omega) (by omega) (by omega)
    (completeClass j (span j) (span_le j) m) S H O rate ?_ ?_ bill
  · intro b x h
    exact ⟨fun t _ l => h.1.1.1.1 t l,h.1.1.1.2⟩
  intro b x h vs cf
  have eq := h.2
  rw [selected,dif_pos h.1] at eq
  obtain ⟨done,len,shape⟩ := (physicalShapes k n j (span j) x b h.1 (span_le j)).choose_spec
  refine cover b x _ h.1.1 ?_ len eq shape vs cf
  have changeSpan (xs : List (Cover.Mark (Fin n)))
      (r : Cover.Complete (firstFrame k x j) (Event.tapes k b) (j+1) (span j) xs) :
      Cover.Complete (firstFrame k x j) (Event.tapes k b) (j+1) 11 xs := by
    rw [show span j = 11 from min_eq_left (by omega)] at r
    exact r
  exact changeSpan _ done

#print axioms frontRows
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
