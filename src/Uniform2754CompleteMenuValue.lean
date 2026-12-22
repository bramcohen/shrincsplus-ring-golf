import Uniform2754CompleteRankGrid
import Uniform2754CompleteSlotSound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

open CarrierFinite CarrierFinite.MarkerExpr
open _root_.Uniform2754

def slotRows (U s r q f : ℕ) (M : Wide.Repair.Hybrid.Menu) : MarkerRaw.Rows :=
  fun a c => MarkerRaw.slotRow U s a.val q (M a c) r (Wide.Repair.quota s q f a c)

def slotGrid (U r q f : ℕ) (M : Policies) : SlotNumbers :=
  fun d h c j e y m => MarkerRaw.fixed U (slotRows U d r q f (M d h)) m c j e y

theorem slot_cap {U r d : ℕ} (hu : 0 < U) (hd : d+4 ≤ 36) (M : Policies)
    (p : Rolling.Census) (σ : CarrierAccept.Shape)
    (m : CarrierFinite.Mask) (hm : m ∈ CarrierFinite.masks) :
    (slotPoly r q f d M p σ m).value ≤ (slotAt (slotGrid U r q f M) d p σ m : ℚ) / (U^4 : ℕ) := by
  let W := slotRows U d r q f (M d (p.b+p.c+p.d))
  have pay : Pays d r q f (M d (p.b+p.c+p.d)) (asPay U W) :=
    fun a c => slot_sound U d q hu hd a (M d (p.b+p.c+p.d) a c) r (Wide.Repair.quota d q f a c)
  exact (count_slots p pay (fun _ _ => row_nn _ _) σ m).trans_eq
    (fixed_eq U hu W m hm _ σ)

def menuValue (n q f d U V : ℕ) :=
  menuNumbers n (rankGrid U)
    (slotGrid V CompletePolicy.defaultBudget q f (CompletePolicy.defaultPolicy q)) d

theorem menuValue_bound {d U V : ℕ} (hu : 0 < U) (hv : 0 < V)
    (lo : 4 ≤ d) (hi : d+4 ≤ 36) :
    BinBound (n:=n) CompletePolicy.defaultBudget q f d (CompletePolicy.defaultPolicy q)
      (rationalMenu (U*V^4) (menuValue n q f d U V)) := by
  apply MenuCaps.bound
  apply grid_of_slots hu lo (by omega)
  intro p σ _ _ m hm
  exact slot_cap hv hi _ p σ m hm

#print axioms menuValue_bound

def allCensus (n : ℕ) := (censusesUpTo n).toFinset.filter fun p => p.load ≤ n

theorem mem_allCensus {p : Rolling.Census} : p ∈ allCensus n ↔ p.load ≤ n :=
  ⟨fun h => (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨List.mem_toFinset.mpr (memCensuses h),h⟩⟩

def invoiceMenu (n q f U V : ℕ) (d : ℕ) := menuValue n q f d U V

def nextGrid (n R d : ℕ) (W : MenuGrid) (T : Grid) : Grid :=
  fun z => roundAbove (rollNum n d W T (allCensus n) z) (R * laneDen n (decide (d=32)))

def gridFrom (n Q R : ℕ) (W : ℕ → MenuGrid) : ℕ → ℕ → Grid
  | 0,_ => terminalGrid Q
  | i+1,d => nextGrid n R d (W d) (gridFrom n Q R W i (d+4))

def fullGrid (n Q R : ℕ) (W : ℕ → MenuGrid) (d : ℕ) :=
  gridFrom n Q R W ((36-d)/4) d

theorem fullSteps {Q R : ℕ} (hq : 0 < Q) (hr : 0 < R) (W : ℕ → MenuGrid) :
    GridSteps n s Q R W (fullGrid n Q R W) (fun _ => allCensus n) := by
  refine ⟨hq,hr,?_,?_,?_,?_⟩
  · intro p _
    exact le_rfl
  · exact fun _ _ _ _ _ h _ => mem_allCensus.mpr h
  · exact fun _ _ _ _ _ h => mem_allCensus.mp h
  intro d _ hd h4 z _
  have e : (36-d)/4 = (36-(d+4))/4+1 := by omega
  have pos := Nat.mul_pos hr (laneDen_pos n (decide (d=32)))
  unfold fullGrid
  rw [e,gridFrom,nextGrid,mul_assoc]
  exact (roundAbove_spec _ _ pos).1

theorem closedMenus {U V : ℕ} (hu : 0 < U) (hv : 0 < V)
    (lo : 4 ≤ s) (hs : s ≤ 36) (h4 : s%4=0) :
    ∀ d ∈ datesFrom s, MenuCaps n q f d U (V^4) (rankGrid U)
      (slotGrid V CompletePolicy.defaultBudget q f (CompletePolicy.defaultPolicy q)) := by
  intro d hd
  obtain ⟨a,b,_⟩ := datesFromMem h4 hs hd
  refine grid_of_slots hu (lo.trans a) (by omega) ?_
  exact fun p σ _ _ m hm => slot_cap hv b _ p σ m hm

#print axioms fullSteps
#print axioms closedMenus

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
