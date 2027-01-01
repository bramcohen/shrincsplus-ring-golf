import Uniform2752LargeFirstReadBoardLiveMenu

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

variable (k : Fin 3) (w : Path) (j : ℕ) (L : Finset (List Arc)) (z : ℕ)

local notation "A" => Finset.sigma (liveLists P k w j L z) (liveMenu P k w j)
local notation "U" => bundles P L z

theorem live_data (xs : List Arc) (hx : xs ∈ liveLists P k w j L z) :
    xs ∈ L ∧ nearTag xs = z ∧ xs.length + P.len xs ≤ q ∧ ∀ x ∈ xs, 7-k.val ≤ j+1+x.1.val := by
  obtain ⟨hl,tag,a,ha⟩ := mem_filter.mp hx
  have live : firstLive P k j w ⟨xs,a⟩ := (mem_filter.mp ha).2
  have size := live.1
  rw [positions_card] at size
  exact ⟨hl,tag,size,start_age k w j live⟩

theorem live_info (y : Bundle P) (hy : y ∈ A) :
    y ∈ U ∧ firstLive P k j w y ∧ y.1 ∈ L ∧ ∀ i, inside (y.2 i) := by
  obtain ⟨mem,live⟩ := (live_iff P k w j L z y).mp hy
  have data := mem_sigma.mp mem
  exact ⟨mem,live,(mem_filter.mp data.1).1,(mem_filter.mp data.2).2⟩

#print axioms live_data
#print axioms live_info
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
