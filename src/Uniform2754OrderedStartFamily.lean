import Uniform2754OrderedStartStable
import Uniform2754OrderedStartHistory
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

theorem memFamily {r : Seed} :
    r ∈ family k B s y P ↔ represented k B s y P r := by
  simp only [family,mem_filter,mem_univ,true_and]

attribute [local irreducible] family

/-- Each physical ticket generates an eligible seed in its row. -/
theorem fits (hj : j < 26) (i : Fin n)
    (cf : firstContact k (j+1) x (b i) (vs i)) (hp : P (b i)) :
    seedsOf (j+1) b vs i ∈ family k (j+1) (censusDate j) ((Event.path k x).site (j+1)) P := by
  rw [memFamily]
  obtain ⟨_,hs,lo,_⟩ := window hj
  obtain ⟨v,hv,lag⟩ := fc_cover (k:=k) (B:=j+1) (r:=x) (y:=b i) (by omega)
  have h := cf.2.1 v hv
  have lane := lane_copies (t:=censusDate j) cf.1
    (exposes_turn cf.1.2.2 cf.1.1.2.1) (by omega) (by omega)
  exact ⟨b i,hp,rfl,lane.1⟩

variable {xs : List (Cover.Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)}
    {H : Fin n → Ticket → Prop}

theorem marked (hj : j < 26)
    (cf : ∀ i, firstContact k (j+1) x (b i) (vs i))
    (past : ∀ i, H i (b i)) (sh : HighSource.shape k (Event.path k x) j xs b)
    (i : Fin n) :
    seedsOf (j+1) b vs i ∈ family k (j+1) (censusDate j) ((Event.path k x).site (j+1))
      (_root_.Uniform2754.OrderedStart.Pivot.prior k j (Event.path k x) xs H i) := by
  refine fits (P:=_root_.Uniform2754.OrderedStart.Pivot.prior k j (Event.path k x) xs H i) hj i (cf i) ?_
  refine ⟨past i,?_⟩
  intro z hz he
  rw [←he]
  exact sh z hz

theorem markedBound (hj : j < 26) (w : Contacts.Path) (y : Site)
    (e : Cover.Complete f p (j+1) 11 xs) (hist : ∀ i, Exposed k (j+1) (H i)) (i : Fin n) :
    let P := _root_.Uniform2754.OrderedStart.Pivot.prior k j w xs H i
    let l := _root_.Uniform2754.OrderedStart.Pivot.depth xs i
    let T := family k (j+1) (censusDate j) y P
    Coins.stable T ∧ Density.bounded (censusDate j) T (density (censusDate j) (j+1+l) P) ∧
      T.card ≤ (_root_.Uniform2754.OrderedStart.Pivot.pool P).card := by
  intro P l T
  obtain ⟨_,hs,lo,_⟩ := window hj
  have limit : l ≤ 10 := _root_.Uniform2754.OrderedStart.Pivot.bounded e i
  have hp : Exposed k (j+1+l) P :=
    ((hist i).later (by omega)).both (_root_.Uniform2754.OrderedStart.Pivot.seenExposure e hj k w i)
  have rep : ∀ r ∈ T, represented k (j+1) (censusDate j) y P r :=
    fun _ h => memFamily.mp h
  exact ⟨familyStable (B:=j+1) (s:=censusDate j) (y:=y) (by omega) (hp.later (by omega)),
    bound (by omega) (by omega) hp rep,sizeBound (by omega) rep⟩

#print axioms marked
#print axioms markedBound
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
