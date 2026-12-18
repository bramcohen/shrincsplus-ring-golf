import Uniform2754ChainRadiusProofJointShiftLightMenu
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


set_option exponentiation.threshold 1500000




open PhysicalSum.ChainRim
namespace WideFinal


set_option maxHeartbeats 4500000


def away (a : Fin 4 → Bool) : Flags := ![false,false,a 0,a 1,a 2,a 3]
def near (a : Fin 2 → Bool) : Flags := ![a 0,a 1,false,false,false,false]
def awayBits (f : Flags) : Fin 4 → Bool := ![f 2,f 3,f 4,f 5]
def nearBits (f : Flags) : Fin 2 → Bool := ![f 0,f 1]

variable (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ)
theorem awayOK (f : Flags) (h : billFlag n d w E L f) :
    billFlag n d w E L (away (awayBits f)) := by
  rcases h with ⟨⟨_,p,q,r,_,_,a,b,c,e⟩,s⟩
  refine ⟨⟨?_,p,q,r,?_,?_,a,b,c,e⟩,s⟩
  all_goals simp [away]

theorem nearOK (f : Flags) (h : billFlag n d w E L f) :
    billFlag n d w E L (near (nearBits f)) := by
  rcases h with ⟨⟨p,_,_,r,a,b,_⟩,_⟩
  refine ⟨⟨p,?_,?_,?_,a,b,?_,?_,?_,?_⟩,?_⟩
  all_goals simp [near] <;> omega

def choices {m : ℕ} (pick : (Fin m → Bool) → Flags) :=
  (univ : Finset (Fin m → Bool)).filter fun a => billFlag n d w E L (pick a)

theorem project {m : ℕ} (pick : (Fin m → Bool) → Flags) (back : Flags → (Fin m → Bool))
    (H : ∀ f, billFlag n d w E L f → billFlag n d w E L (pick (back f)))
    (F : Flags → ℕ) (e : ∀ f, F (pick (back f)) = F f) :
    (surfaceFlags n d w E L).sup F = (choices n d w E L pick).sup (fun x => F (pick x)) := by
  apply le_antisymm
  · refine Finset.sup_le fun f hf => ?_
    rw [←e f]
    have hh : back f ∈ choices n d w E L pick :=
      mem_filter.mpr ⟨mem_univ _,H f (mem_filter.mp hf).2⟩
    exact Finset.le_sup (f:=fun x => F (pick x)) hh
  · refine Finset.sup_le fun a ha => ?_
    have hh : pick a ∈ surfaceFlags n d w E L :=
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
    exact Finset.le_sup (f:=F) hh

theorem awayGroup (f : Flags) :
    coldGroups (upperProfile n d w E L (away (awayBits f))) =
    coldGroups (upperProfile n d w E L f) := rfl

theorem nearGroup (f : Flags) :
    hotGroups (upperProfile n d w E L (near (nearBits f))) =
    hotGroups (upperProfile n d w E L f) := rfl

theorem quietGroup (f : Flags) :
    quietGroups (upperProfile n d w E L (near (nearBits f))) =
    quietGroups (upperProfile n d w E L f) := rfl

def coldRows (x y : ℕ) :=
  (choices n d w E L away).sup fun f =>
    laneWord (coldGroups (upperProfile n d w E L (away f))) 0 x y

def hotRows (x y : ℕ) :=
  (choices n d w E L near).sup fun f =>
    laneWord (hotGroups (upperProfile n d w E L (near f))) 1 x y -
    laneWord (quietGroups (upperProfile n d w E L (near f))) 1 x y

def quietRows (x y : ℕ) :=
  (choices n d w E L near).sup fun f =>
    laneWord (quietGroups (upperProfile n d w E L (near f))) 1 x y

def splitLanes (b A : ℕ) (F : OwnerFee) :=
  ∑ p ∈ range (min 25 b+1), ∑ t ∈ admissibleAges b A p,
    ∑ D ∈ range (b-p+1), ∑ k ∈ range (D+1),
      coldRows n d w E L (p-t) (D-k) *
        (hotRows n d w E L t k * F p t false D k + quietRows n d w E L t k * F p t true D k)

theorem splitLanesEq (b A : ℕ) (F : OwnerFee) :
    upperLanes (surfaceFlags n d w E L) (upperProfile n d w E L) b A F =
      splitLanes n d w E L b A F := by
  unfold upperLanes splitLanes
  refine sum_congr rfl fun p _ => sum_congr rfl fun t _ =>
    sum_congr rfl fun D _ => sum_congr rfl fun k _ => ?_
  dsimp only
  refine congrArg₂ Nat.mul ?_ (congrArg₂ Nat.add (congrArg₂ Nat.mul ?_ rfl) (congrArg₂ Nat.mul ?_ rfl))
  · exact project n d w E L away awayBits (awayOK n d w E L) _ (fun f => rfl)
  · exact project n d w E L near nearBits (nearOK n d w E L) _ (fun f => rfl)
  · exact project n d w E L near nearBits (nearOK n d w E L) _ (fun f => rfl)
#print axioms splitLanesEq
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
