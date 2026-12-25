import Uniform2752LightStripBridge

/-! UNTESTED. Use a single comparison per stage and fixed first count. The old bounds field is ignored, so it can be uniformly zero. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad


open FittedLoad (Arrivals)
open _root_.Uniform2754.LightNumericBill (Strips)

def TileData.direct (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu)
    (T : Arrivals) (S : Stock) : TileData :=
  { D with bounds := splitBounds (D.load t base) t D.tags D.slots D.extra T S }

def TileData.liveStrip (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu)
    (T : Arrivals) (S : Stock) (s : Strips) (i : Fin 3) (k : ℕ) :=
  let F := D.load t base
  ((List.range (t.val+2-k)).all fun x =>
    F.liveFullTile t D.tags D.slots D.extra D.hits T i (S i) k x) &&
  ((List.range 7).all fun j =>
    stripTest (t.val+1) (D.direct t base T S).bounds s (j+1) i k)

theorem TileData.direct_checked {D : TileData} {t : Fin 28} {base : Fin 3 → ℕ → Menu}
    {T : Arrivals} {S : Stock} {s : Strips}
    (flight : 19 ≤ t.val → Reuse.Check grid D.cuts t)
    (sources : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ flag d f g,
      (packedAt D.cuts 0 base t).sourceTile t D.first D.last flag d f g k x = true)
    (paid : ∀ i, ∀ k ≤ t.val+1, D.liveStrip t base T S s i k = true) :
    (D.direct t base T S).Checked t base T S ∧
    ∀ b, 1 ≤ b → b ≤ 7 → ∀ i, ∀ k ≤ t.val+1,
      stripTest (t.val+1) (D.direct t base T S).bounds s b i k = true := by
  simp only [liveStrip, Bool.and_eq_true, List.all_eq_true, List.mem_range] at paid
  constructor
  · let keep : PrefixMask := fun _ _ _ _ => false
    change (D.liveFill t base T S keep).Checked t base T S
    apply TileData.live_checked flight sources
    intro i k hk x hx
    simpa [liveCheck, prefixTest, keep] using (paid i k hk).1 x (by omega)
  · intro b lo hi i k hk
    have h := (paid i k hk).2 (b-1) (by omega)
    rwa [show b-1+1 = b by omega] at h

#print axioms TileData.direct_checked
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
