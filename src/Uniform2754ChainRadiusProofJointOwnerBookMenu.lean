import Uniform2754ChainRadiusProofJointLedger
import Uniform2754ChainRadiusProofJointOwnerBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint

theorem allowFlag {n : ℕ} {d : Fin 4} {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (P : LatePair.Possible n d w E L freq) : legalFlag n w E L (flags freq) := by
  have count := P.count
  have hx := P.hot
  have hy := P.warm
  have hz : tierSize freq 3 ≤ w.z := by
    have h := P.cold
    split at h <;> omega
  obtain ⟨a,b,c,d⟩ := sizes freq
  have bit (x : ℕ) : (decide (0<x)).toNat ≤ x := by
    cases x <;> simp
  have e0 : flags freq 0 = decide (0 < freq (4,1,4,1)) := rfl
  have e1 : flags freq 1 = decide (0 < freq (8,0,8,1)) := rfl
  have e2 : flags freq 2 = decide (0 < freq (4,0,4,0)) := rfl
  have e3 : flags freq 3 = decide (0 < freq (8,0,8,0)) := rfl
  have e4 : flags freq 4 = decide (0 < freq (1,0,4,0)) := rfl
  have e5 : flags freq 5 = decide (0 < freq (1,0,8,0)) := rfl
  simp only [legalFlag,e0,e1,e2,e3,e4,e5,decide_eq_true_eq]
  have h0 := bit (freq (4,1,4,1))
  have h1 := bit (freq (8,0,8,1))
  have h2 := bit (freq (4,0,4,0))
  have h3 := bit (freq (8,0,8,0))
  have h4 := bit (freq (1,0,4,0))
  have h5 := bit (freq (1,0,8,0))
  refine ⟨by omega,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_⟩
  · exact (P.marks (4,1,4,1) (by decide) (by decide) (by decide) (by decide)).2
  · exact (P.marks (8,0,8,1) (by decide) (by decide) (by decide) (by decide)).2
  · exact (P.marks (4,0,4,0) (by decide) (by decide) (by decide) (by decide)).2
  · exact (P.marks (8,0,8,0) (by decide) (by decide) (by decide) (by decide)).2
  · exact (P.marks (1,0,4,0) (by decide) (by decide) (by decide) (by decide)).2
  · exact (P.marks (1,0,8,0) (by decide) (by decide) (by decide) (by decide)).2


def billFlag (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) (f : Flags) :=
  legalFlag n w E L f ∧ (f 4).toNat + (f 5).toNat ≤ (if d.val ≤ 1 then w.z else 0)

theorem allowBillFlag {n : ℕ} {d : Fin 4} {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (P : LatePair.Possible n d w E L freq) : billFlag n d w E L (flags freq) := by
  refine ⟨allowFlag P,?_⟩
  have bit (x : ℕ) : (decide (0<x)).toNat ≤ x := by cases x <;> simp
  have h := P.cold
  obtain ⟨_,_,_,z⟩ := sizes freq
  have h4 := bit (freq (1,0,4,0))
  have h5 := bit (freq (1,0,8,0))
  have e4 : flags freq 4 = decide (0 < freq (1,0,4,0)) := rfl
  have e5 : flags freq 5 = decide (0 < freq (1,0,8,0)) := rfl
  rw [e4,e5]
  omega

variable (R : ℕ) (B : TariffBook)
def bookEntry (i : Fin 3) (n : ℕ) (d : Fin 4) (incoming first : Bool)
    (w : Window) (E L : ℕ) (a : Flags) : ℚ :=
  Paired.Duty.billEnd (Event.width i) w.k (fun t => if t then L else E)
    d incoming first (bookQuote R B i n d incoming first (E+L) (upperProfile n d w E L a))

def familyMenus : Menus :=
  fun i n d incoming first w E L =>
    (insert 0 (((univ : Finset Flags).filter (billFlag n d w E L)).image
      (bookEntry R B i n d incoming first w E L))).max' (insert_nonempty _ _)

theorem familySupport [Fact _root_.Uniform2754.WarmReplay] (paid : TariffBookPaid R B) {i : Fin 3} {n : ℕ} {d : Fin 4} {w : Window}
    {g : Fin n → Status} {incoming first : Bool} (lo : 3 ≤ n) (hi : n ≤ 28)
    (h : Paired.Duty.Tagged 7 g w) :
    Paired.Duty.Supports (Event.width i) 26 d (netComputed PhysicalSum.ChainRim.guide i n d)
      incoming first g w (familyMenus R B i n d) := by
  intro p hp
  let E := Paired.load p false
  let L := Paired.load p true
  let a := flags (pickFrequency d g p)
  have H := LatePair.possible h hp d
  have mem : a ∈ ((univ : Finset Flags).filter (billFlag n d w E L)) :=
    mem_filter.mpr ⟨mem_univ _,allowBillFlag H⟩
  change _ ≤ familyMenus R B i n d incoming first w E L
  rw [familyMenus]
  refine le_trans (b:=bookEntry R B i n d incoming first w E L a) ?_
    (le_max' _ _ (mem_insert_of_mem (mem_image_of_mem (bookEntry R B i n d incoming first w E L) mem)))
  have eq : (fun t : Bool => if t then Paired.load p true else Paired.load p false) =
      Paired.load p := by funext t; cases t <;> rfl
  simp only [bookEntry,E,L,eq]
  exact panelByCell hi h hp (bookOK paid H (actualDecode h hp d) lo hi i incoming first)

def familyDeck : LossDeck := deck (continuation (familyMenus R B)) (onLast (familyMenus R B))
theorem familyChecked [Fact _root_.Uniform2754.WarmReplay] (paid : TariffBookPaid R B) :
    Due PhysicalSum.ChainRim.guide (familyDeck R B) := by
  apply dutyMenus
  intro i n lo hi d
  constructor
  · intro incoming g w h
    exact familySupport R B paid lo hi h
  intro g h
  exact familySupport R B paid lo hi (Paired.Duty.Tagged.start ⟨Paired.Duty.fits h,h.ready,h.marks⟩)

theorem familyRetain [Fact _root_.Uniform2754.WarmReplay] (paid : TariffBookPaid R B) {unit : ℕ} (hu : 0 < unit) :
    (∑ i : Fin 26,retainedAt i) ≤
      directPrice unit (fun _ q d => directWord q d) + dutyPrice (familyDeck R B) + 123/1000 :=
  exactPrice hu (familyChecked R B paid)
#print axioms familyRetain
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
