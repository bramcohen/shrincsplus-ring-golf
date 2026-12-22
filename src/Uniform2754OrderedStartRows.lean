import Uniform2754OrderedStartFamily
import Uniform2754CompleteRowBins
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

/-- For each row fix the initial target site. The tape-indexed predicates
describe admissible owner tickets, including all their marked visits. -/
theorem rows (hj : j < 26) (m : Fin 9) (y : J → Site)
    (P : J → Tape → Fin n → Ticket → Prop) (O : J → Finset (PrefixCode n))
    (d : J → Fin n → ℕ) (lo : ∀ a i, d a i ≤ censusDate j)
    (exp : ∀ a t i, Exposed k (d a i) (P a t i))
    (shift : ∀ a (u : Bonus n) t, P a (Coins.shift u t) = P a t)
    (cover : ∀ b x, completeClass j (span j) (span_le j) m k n b x →
      ∃ a, y a = (Event.path k x).site (j+1) ∧
        (∀ u, (CarrierEncode.owners (b,x),CarrierEncode.front (censusDate j) (drawOf (b,x)) u) ∈ O a) ∧
        ∀ i, P a (turnTape x) i (b i))
    (wave : WaveCap n q f) (g : ℕ) (M : Policies)
    (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (budget : ∀ r ∈ datesFrom (censusDate j), CarrierSupply.BinBound (n:=n) g q f r M (W r)) :
    piece k n j m ≤ Load.unitCap k *
      ((∑ a, rowRate (j+1) (censusDate j)
        (fun t i => density (censusDate j) (d a i) (P a t i))
        (fun t i => family k (j+1) (censusDate j) (y a) (P a t i))
        (fun r => (binTable n (W r)).step r) * Fintype.card Tape * (O a).card) /
          Fintype.card Ticket) / Fintype.card (Bucket n) := by
  obtain ⟨h4,hs,ht,_⟩ := window hj
  refine rowBins (k:=k) (B:=j+1) (j:=j) h4 hs (by omega) (by omega) (by omega)
    (completeClass j (span j) (span_le j) m)
    (fun a t i => family k (j+1) (censusDate j) (y a) (P a t i)) O
    ?_ ?_ (fun a t i => density (censusDate j) (d a i) (P a t i)) ?_ ?_ ?_
    wave g M W budget
  · intro b x h
    exact ⟨fun t _ l => h.1.1.1.1 t l,h.1.1.1.2⟩
  · intro b x ok vs cf
    obtain ⟨a,eq,code,all⟩ := cover b x ok
    refine ⟨a,code,fun i => ?_⟩
    rw [eq]
    exact fits hj i (cf i) (all i)
  · intro a t i
    exact familyStable (by omega) ((exp a t i).later (lo a i))
  · intro a u t
    rw [shift a u t]
  intro a t i
  apply bound (B:=j+1) (y:=y a) (by omega) (lo a i) (exp a t i)
  intro r h
  exact memFamily.mp h

#print axioms Seeds.rows
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
