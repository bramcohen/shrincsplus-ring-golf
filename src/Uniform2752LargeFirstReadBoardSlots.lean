import Uniform2752LargeFirstReadBoardFalling

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
open Contacts.Sieve.Large Contacts.Sieve.Small
namespace Board
variable {q h : ℕ} {P : Plan q} {D : Finset (Bundle P)}
    {F N : Type} [DecidableEq F] [DecidableEq N] {t : Timeline} {c : Change}
local notation "X" => Board t c (Markers D) F N h

def largeIndex (xs : List Arc) (x : ↥xs.toFinset) :=
  (List.mem_iff_get.mp (List.mem_toFinset.mp x.property)).choose

theorem large_get (xs : List Arc) (x : ↥xs.toFinset) :
    xs.get (largeIndex xs x) = x.val :=
  (List.mem_iff_get.mp (List.mem_toFinset.mp x.property)).choose_spec

theorem largeIndex_inj (xs : List Arc) : Function.Injective (largeIndex xs) := by
  intro x y h
  exact Subtype.ext ((large_get _ _).symm.trans ((congrArg xs.get h).trans (large_get _ _)))

theorem largeIndex_get (xs : List Arc) (nd : xs.Nodup) (i : Fin xs.length) :
    largeIndex xs ⟨xs.get i,List.mem_toFinset.mpr (List.get_mem xs i)⟩ = i :=
  nd.get_inj_iff.mp (large_get _ _)

def smallIndex (y : Bundle P) (i : Fin (P.len y.1)) : Fin (List.ofFn y.2).length :=
  Fin.cast List.length_ofFn.symm i

theorem small_get (y : Bundle P) (i : Fin (P.len y.1)) :
    (List.ofFn y.2).get (smallIndex y i) = y.2 i := by
  simp [smallIndex,List.get_eq_getElem]

theorem small_onto (y : Bundle P) : Function.Surjective (smallIndex y) := by
  intro i
  exact ⟨Fin.cast List.length_ofFn i,Fin.ext rfl⟩

#print axioms largeIndex_get
#print axioms small_get
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
