import Uniform2754LightBandTile
import Uniform2754LightPairedTail
import Uniform2754LightPairedRoot

/-! UNTESTED. The last two stages use the same count partition as the earlier stages. The two tail layouts keep their separate tag encodings. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def pairedTailTile (u q : ℕ) (base : Menu) (T : WeightTable) (W : Bool → WeightTable)
    (slots extra : ℕ → ℕ) (k x : ℕ) :=
  let test := bandTile q (1000 * advanceUnit u 2 q 1) base
    (fun h w => 999 * pairedPass u 2 q T (W h) w)
  test 16 (fun n => 4*(n%16)) slots k x &&
    test 8 (fun n => 16*(n/2%4)+4*(n%2)+1) extra k x

theorem pairedTail_of_tiles {u q : ℕ} {base : Menu} {T : WeightTable} {W : Bool → WeightTable}
    {slots extra : ℕ → ℕ}
    (ok : ∀ k ≤ q, ∀ x ≤ q-k, pairedTailTile u q base T W slots extra k x = true) :
    pairedTail u q base T W slots extra = true := by
  simp only [pairedTailTile, Bool.and_eq_true] at ok
  simp only [pairedTail, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  exact ⟨fun n hn => field_of_bandTiles (q := q) (width := 16)
      (fun k hk x hx => (ok k hk x hx).1) n hn,
    fun n hn => field_of_bandTiles (q := q) (width := 8)
      (fun k hk x hx => (ok k hk x hx).2) n hn⟩

def pairedRootTile (u q : ℕ) (base : Menu) (T : WeightTable) (W : Bool → WeightTable)
    (hits : ℕ → ℕ) :=
  bandTile q (1000 * advanceUnit u 1 q 1) base
    (fun h w => 999 * pairedPass u 1 q T (W h) w) 4 (fun n => 16*(n%4)) hits

theorem pairedRootCaps_of_tiles {u q : ℕ} {base : Menu} {T : WeightTable} {W : Bool → WeightTable}
    {hits : ℕ → ℕ}
    (ok : ∀ k ≤ q, ∀ x ≤ q-k, pairedRootTile u q base T W hits k x = true) :
    pairedRootCaps u q base T W hits = true := by
  unfold pairedRootTile at ok
  simp only [pairedRootCaps, List.all_eq_true, List.mem_range]
  exact fun n hn => field_of_bandTiles ok n hn

#print axioms pairedTail_of_tiles
#print axioms pairedRootCaps_of_tiles
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
