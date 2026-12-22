import Uniform2754OrderedStartPattern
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

namespace Prefix

variable {m : Fin 9}
attribute [local irreducible] support codes

theorem rowCovers (hj : j < 26) (hc : validCut j s) (b : Bucket n) (x : Ticket)
    (h : completeClass j (span j) (span_le j) m k n b x) :
    ∃ a : ↥(support k n j m), (row hj hc a).coded b x := by
  let z := (b,x)
  let a : ↥(support k n j m) := ⟨pattern k j z,memSupport.mpr ⟨z,h,rfl⟩⟩
  refine ⟨a,⟨zeroRank x,fixedSelf _ _,rfl,rfl⟩,?_,?_⟩
  · intro i
    refine ⟨zeroRank (b i),⟨fixedSelf _ _,?_⟩,rfl,rfl⟩
    have sh := (selectedShape hj z (show realizes k m a.val z from ⟨h,rfl⟩)).2
    have same : word (j+1) (origin a).2 = word (j+1) x :=
      congrArg Pattern.target (originOk a).2
    intro r hr he
    have mr := sh r hr
    rw [he] at mr
    change matchesAt k (Event.path k (origin a).2) j r (zeroRank (b i))
    unfold matchesAt
    rw [sameFrame k same]
    exact mr
  intro u
  change (CarrierEncode.owners z,CarrierEncode.front s (drawOf z) u) ∈ codes s k m a.val
  unfold codes
  exact mem_filter.mpr ⟨mem_univ _,z,⟨h,rfl⟩,u,rfl⟩

def invoice (k : Fin 3) (n j : ℕ) (m : Fin 9) (hj : j < 26) (hc : validCut j s) (F : ℕ → ℚ) :=
  ∑ a : ↥(support k n j m), (row hj hc a).estimate F

theorem invoiceBound (k : Fin 3) (hn : 0 < n) (hj : j < 26) (hc : validCut j s) (m : Fin 9)
    (wave : WaveCap n q f) (g : ℕ) (M : Policies)
    (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (budget : ∀ d ∈ datesFrom s, CarrierSupply.BinBound (n:=n) g q f d M (W d))
    (F : ℕ → ℚ) (cap : ∀ h ≤ n, degreeRate h
      (rawTable s (fun d => (binTable n (W d)).step d)) ≤ F h) :
    piece k n j m ≤ Load.unitCap k *
      (invoice k n j m hj hc F / Fintype.card Ticket) / Fintype.card (Bucket n) :=
  PhysicalRow.codedNumeric hn hj hc m (row (k:=k) (n:=n) (m:=m) hj hc) (rowCovers hj hc)
    wave g M W budget F cap

#print axioms invoiceBound
end Prefix
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
