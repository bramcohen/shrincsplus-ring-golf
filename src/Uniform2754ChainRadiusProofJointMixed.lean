import Uniform2754ChainRadiusProofJointGauge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000

open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair

open PhysicalSum.ChainRim.Duty.LatePair.Joint
open PhysicalSum.ChainRim.PackedRow

def eligibleFlags (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) :=
  (addresses n d w E L).image (fun a => flags (atAddress n w E L a))

def Receipted (i : Fin 3) (n : ℕ) (d : Fin 4) (incoming first : Bool)
    (w : Window) (E L : ℕ) (price : ℚ) :=
  ∀ f ∈ eligibleFlags n d w E L, ∃ a : Sheet n (Event.width i) d w E L f,
    Paired.Duty.billEnd (Event.width i) w.k (fun t => if t then L else E) d incoming first
      (boundQuote a incoming) ≤ price

def Accepted (V : Menus) :=
  ∀ i n d (incoming first : Bool) w E L, n ≤ 28 →
    prunedMenus i n d incoming first w E L ≤ V i n d incoming first w E L ∨
    Receipted i n d incoming first w E L (V i n d incoming first w E L)

theorem approve [Fact _root_.Uniform2754.WarmReplay] {V : Menus} (ok : Accepted V)
    {i : Fin 3} {n : ℕ} {d : Fin 4} {w : Window}
    {g : Fin n → Status} {incoming first : Bool} (hi : n ≤ 28) (h : Paired.Duty.Tagged 7 g w) :
    Paired.Duty.Supports (Event.width i) 26 d (netComputed PhysicalSum.ChainRim.guide i n d)
      incoming first g w (V i n d) := by
  intro p hp
  let E := Paired.load p false
  let L := Paired.load p true
  rcases ok i n d incoming first w E L hi with base|receipt
  · exact (prunedSupport (i:=i) (d:=d) (incoming:=incoming) (first:=first) hi h p hp).trans base
  let freq := pickFrequency d g p
  have H : LatePair.Possible n d w E L freq := LatePair.possible h hp d
  let a : Address := (tierSize freq 2,tierSize freq 3,flags freq)
  have val : atAddress n w E L a = freq := actualDecode h hp d
  have mem : a ∈ addresses n d w E L := by
    refine mem_filter.mpr ⟨?_,by rw [val];exact H⟩
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le H.warm),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le H.cold),mem_univ _⟩⟩
  obtain ⟨sheet,pay⟩ := receipt (flags freq) (mem_image.mpr ⟨a,mem,congrArg flags val⟩)
  have eq : Paired.load p = (fun t => if t then L else E) := by funext t; cases t <;> rfl
  apply (boundedPanel hi h hp sheet).trans
  exact (congrArg (fun k => Paired.Duty.billEnd (Event.width i) w.k k d incoming first
    (boundQuote sheet incoming)) eq).le.trans pay

def mixedDeck (V : Menus) : LossDeck := deck (continuation V) (onLast V)

theorem mixedDue [Fact _root_.Uniform2754.WarmReplay] {V : Menus} (ok : Accepted V) :
    Due PhysicalSum.ChainRim.guide (mixedDeck V) := by
  apply dutyMenus
  intro i n lo hi d
  constructor
  · intro incoming g w h
    exact approve ok hi h
  intro g h
  exact approve ok hi (Paired.Duty.Tagged.start ⟨Paired.Duty.fits h,h.ready,h.marks⟩)

theorem mixedRetain [Fact _root_.Uniform2754.WarmReplay] {V : Menus} (ok : Accepted V) {unit : ℕ} (hu : 0 < unit) :
    (∑ i : Fin 26,retainedAt i) ≤
      directPrice unit (fun _ q d => directWord q d) + dutyPrice (mixedDeck V) + 123/1000 :=
  exactPrice hu (mixedDue ok)

#print axioms mixedRetain
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

