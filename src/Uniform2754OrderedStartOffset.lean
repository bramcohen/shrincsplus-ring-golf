import Uniform2754OrderedStartFront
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

theorem translate (z y a : Site) (B t : ℕ) :
    AnyCut.normal z B t (y + a) = AnyCut.normal z B t y + a := by
  apply Fin.ext
  simp only [AnyCut.normal,siteAt,Fin.val_add]
  omega

/-- At the aligned census every first contact has already occurred.
Thus relative site tests agree on physical tickets and rolling seeds. -/
theorem offset {n j : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n} {vs : Fin n → Role}
    (hj : j < 26) (i : Fin n) (cf : firstContact k (j+1) x (b i) (vs i)) (a : Site) :
    (play (seedsOf (j+1) b vs i)).site (censusDate j) =
      (goal (j+1) (turnTape x)).site (censusDate j) + a ↔
    (Event.path k (b i)).site (censusDate j) = (Event.path k x).site (censusDate j) + a := by
  obtain ⟨_,hs,lo,_⟩ := window hj
  obtain ⟨v,hv,lag⟩ := fc_cover (k:=k) (B:=j+1) (r:=x) (y:=b i) (by omega)
  have h := cf.2.1 v hv
  have lane := lane_copies (t:=censusDate j) cf.1
    (exposes_turn cf.1.2.2 cf.1.1.2.1) (by omega) (by omega)
  have target := goal_copies (t:=censusDate j)
    (r := (turnTape x,fun i => turnTape (b i))) k
    (exposes_turn (readBitsOk x (j+1) (46-(j+1))).2
      (by rw [(readBitsOk x (j+1) (46-(j+1))).1];omega)) (by omega) (by omega)
  change (simulated (j+1) (turnTape (b i)) (vs i)).site _ = _ ↔ _
  rw [lane.1,target.1,←translate,normalEq]

#print axioms offset
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
