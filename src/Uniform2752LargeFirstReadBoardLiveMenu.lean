import Uniform2752LargeFirstReadBoardArrayCost
import Uniform2752LargeFirstReadTagSum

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

variable (P : Plan q) (k : Fin 3) (w : Path) (j : ℕ) (L : Finset (List Arc)) (z : ℕ)

def liveMenu (xs : List Arc) :=
  (Contacts.Sieve.Small.supported (P.len xs) univ).filter fun a => firstLive P k j w ⟨xs,a⟩

def liveLists :=
  L.filter fun xs => nearTag xs = z ∧ (liveMenu P k w j xs).Nonempty

local notation "A" => Finset.sigma (liveLists P k w j L z) (liveMenu P k w j)
local notation "U" => bundles P L z

theorem live_iff (y : Bundle P) : y ∈ A ↔ y ∈ U ∧ firstLive P k j w y := by
  constructor
  · intro hy
    obtain ⟨left,right⟩ := mem_sigma.mp hy
    obtain ⟨h,tag,_⟩ := mem_filter.mp left
    obtain ⟨a,b⟩ := mem_filter.mp right
    exact ⟨mem_sigma.mpr ⟨mem_filter.mpr ⟨h,tag⟩,a⟩,b⟩
  rintro ⟨mem,b⟩
  obtain ⟨left,a⟩ := mem_sigma.mp mem
  obtain ⟨h,tag⟩ := mem_filter.mp left
  have inside : y.2 ∈ liveMenu P k w j y.1 := mem_filter.mpr ⟨a,b⟩
  exact mem_sigma.mpr ⟨mem_filter.mpr ⟨h,tag,y.2,inside⟩,inside⟩

theorem live_sub : A ⊆ U :=
  fun y hy => ((live_iff P k w j L z y).mp hy).1

theorem live_off (y : Bundle P) (hy : y ∈ U) (out : y ∉ A) :
    firstWeight P k j w 1 y = 0 := by
  exact if_neg (fun h => out ((live_iff P k w j L z y).mpr ⟨hy,h⟩))

#print axioms live_iff
#print axioms live_off
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
