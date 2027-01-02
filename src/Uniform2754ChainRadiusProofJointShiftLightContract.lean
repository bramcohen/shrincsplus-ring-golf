import Uniform2754ChainRadiusProofJointShiftSurface
import Uniform2754ChainRadiusProofJointShiftWideMenu
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
section
section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000




open PhysicalSum.ChainRim
namespace WideFinal


set_option maxHeartbeats 4500000

theorem seats (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) (f : Flags)
    (hf : billFlag n d w E L f) :
    mass (upperProfile n d w E L f) (fun _ => 1) = n-w.k-E-L ∧
    mass (upperProfile n d w E L f) (fun c => c.2.2.2) = w.x := by
  obtain ⟨hl, hc⟩ := hf
  simp only [legalFlag] at hl
  obtain ⟨h1,h2,h3,h4,_⟩ := hl
  simp [LatePair.mass,ten,upperProfile,upperCold,LatePair.decode]
  <;> omega

def envelope (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) :=
  let b := n-w.k-E-L
  let H := fun t : Bool => if t then L else E
  ∑ s ∈ range (populationSize w.k H+1),
    upperLanes (surfaceFlags n d w E L) (upperProfile n d w E L) b w.x (fun p t a D j =>
      ∑ m ∈ Paired.Duty.selected d inc fst,
        let l := Partial.due inc d m
        weight C (Event.width i) w.k H n b (E+L) s l m *
          chosenFees R n d m l.card b s w.x p t a D j)

theorem envelopeBound (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) :
    tariff C R i n d inc fst w E L ≤ envelope C R i n d inc fst w E L := by
  unfold tariff
  refine Finset.sup_le fun f hf => ?_
  obtain ⟨eb,ea⟩ := seats n d w E L f (mem_filter.mp hf).2
  simp only [entry,price,envelope,eb,ea]
  have hh : f ∈ surfaceFlags n d w E L := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2⟩
  exact sum_le_sum fun s _ => ownerLanes _ (upperProfile n d w E L) _ _ _ _ hh

#print axioms envelopeBound
end WideFinal
end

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

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000




open PhysicalSum.ChainRim
namespace WideFinal


set_option maxHeartbeats 4500000


def advance (w : Window) (E L : ℕ) : Window := {w with k := w.k+E+L}

theorem surfaceEq (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) :
    surfaceFlags n d w E L = surfaceFlags n d (advance w E L) 0 0 := by
  unfold surfaceFlags
  apply Finset.ext
  intro f
  rw [Finset.mem_filter,Finset.mem_filter]
  rfl

theorem profileEq (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) :
    upperProfile n d w E L = upperProfile n d (advance w E L) 0 0 := by
  funext f
  simp [upperProfile,advance,Nat.sub_sub]

theorem splitSum (n : ℕ) (d : Fin 4) (w : Window) (b A : ℕ) (I : Finset Mask)
    (V : Mask → ℕ) (F : Mask → OwnerFee) :
    (∑ m ∈ I,V m * splitLanes n d w 0 0 b A (F m)) =
      splitLanes n d w 0 0 b A (fun p t a D k => ∑ m ∈ I,V m * F m p t a D k) := by
  simp only [splitLanes,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  ring

def cached (R n : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask) (r : ℕ) :=
  splitLanes n d w 0 0 (n-w.k) w.x (chosenFees R n d m r (n-w.k) s w.x)

def contracted (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) :=
  let H := fun t : Bool => if t then L else E
  let z := advance w E L
  ∑ s ∈ range (populationSize w.k H+1),
    ∑ m ∈ Paired.Duty.selected d inc fst,
      let l := Partial.due inc d m
      weight C (Event.width i) w.k H n (n-z.k) (E+L) s l m *
        cached R n d z s m l.card

theorem contractedEq (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) :
    envelope C R i n d inc fst w E L = contracted C R i n d inc fst w E L := by
  have eb : n-w.k-E-L = n-(advance w E L).k := by simp [advance,Nat.sub_sub]
  simp only [envelope,contracted,cached,eb,surfaceEq n d w E L,profileEq n d w E L,splitLanesEq]
  refine sum_congr rfl fun s _ => ?_
  symm
  exact splitSum n d (advance w E L) _ _ _ (fun m =>
    weight C (Event.width i) w.k (fun a => if a then L else E) n (n-(advance w E L).k)
      (E+L) s (Partial.due inc d m) m)
    (fun m => chosenFees R n d m (Partial.due inc d m).card (n-(advance w E L).k) s w.x)

#print axioms contractedEq
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
