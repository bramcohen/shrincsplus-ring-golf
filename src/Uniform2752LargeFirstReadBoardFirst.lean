import Uniform2752LargeFirstReadTagSum
import Uniform2752LargeFirstReadBoardCost
import Uniform2752LargeFirstReadStaticSites

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open BoundaryFrame Contacts.Sieve.Large Contacts.Sieve.Small
namespace Board

variable {q : ℕ} {P : Plan q} {F N : Type} {t : Timeline} {c : Change} {h : ℕ}

abbrev Positions (y : Bundle P) := Contacts.Sieve.Small.Pick y.1 (List.ofFn y.2)

/-- The tag retains the entire choice of the first list. Only one list
is ever selected. Two equal coordinates in different lists can therefore
use different ranks without changing any sum. -/
structure Markers (D : Finset (Bundle P)) where
  choice : ↥D
  slot : Positions choice.val

instance (D : Finset (Bundle P)) : DecidableEq (Markers D) := Classical.typeDecidableEq _

instance (D : Finset (Bundle P)) : Fintype (Markers D) :=
  Fintype.ofEquiv (Σ y : ↥D, Positions y.val)
    ⟨fun a => ⟨a.1,a.2⟩,fun a => ⟨a.choice,a.slot⟩,fun _ => rfl,fun _ => rfl⟩

def atMarker (w : Path) (j : ℕ) (y : Bundle P) (z : Positions y) :=
  let g := age y.1 (List.ofFn y.2)
  let x := coordX y.1 (List.ofFn y.2)
  atPoint (markerDate j g z) (markerSource w j g x z)

variable {D : Finset (Bundle P)}

def includeMark {y : Bundle P} (hy : y ∈ D) : Positions y ↪ Markers D where
  toFun z := ⟨⟨y,hy⟩,z⟩
  inj' := by
    intro x z e
    exact (eq_of_heq (Markers.mk.inj e).2)

def marked (w : Path) (j : ℕ) (v : Markers D) := atMarker w j v.choice.val v.slot

def earlier (w : Path) (j : ℕ) (v : Markers D) :=
  Reads.firstRank (atMarker w j v.choice.val) v.slot

variable [DecidableEq F] [DecidableEq N]

def firstSites (D : Finset (Bundle P)) (y : Bundle P) : Finset (Board t c (Markers D) F N h) :=
  if hy : y ∈ D then univ.image (fun z => mark (includeMark hy z)) else ∅

theorem mem_firstSites {y : Bundle P} (hy : y ∈ D)
    {v : Board t c (Markers D) F N h} (hv : v ∈ firstSites D y) :
    ∃ z, mark (includeMark hy z) = v := by
  rw [firstSites,dif_pos hy,mem_image] at hv
  exact ⟨hv.choose,hv.choose_spec.2⟩

#print axioms mem_firstSites
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
