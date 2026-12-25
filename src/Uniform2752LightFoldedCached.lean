import Uniform2752LightFoldedCache
import Uniform2752LightDirectTerminal

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightFoldedCached` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. The load-three cache joined to its consumers. `folded_cached` is `folded_fields` for `cachedTags` and
`cachedHits` given the digit checks of the retained rows (`folded_cached_absent`: no check at all). `cachedInitial p cache`
is `initialPayload p` with the cached tags and hits; `cachedInitial_eq` shows it equals `initialPayload p` for checked rows,
and `cachedInitial_absent` needs no check. Only load three is touched. No `sorry`. -/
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
namespace FittedLoad

theorem folded_cached (p : Fin 3 → ℕ → Menu) (cache : Fin 3 → ℕ → ℕ × ℕ)
    (ok : ∀ i m, 0 < (cache i m).1 → ∀ n, n < 384 →
      _root_.Uniform2754.LightLiveFit.unpackFast (cache i m).1 (cache i m).2 n =
        foldedRow (neutralMenu p) i m n) :
    StoredChecks (neutralMenu p) (cachedTags (neutralMenu p) cache) (cachedHits (neutralMenu p) cache) := by
  rw [cachedTags_eq (neutralMenu p) cache ok, cachedHits_eq (neutralMenu p) cache ok]
  exact folded_fields p

theorem folded_cached_absent (p : Fin 3 → ℕ → Menu) :
    StoredChecks (neutralMenu p) (cachedTags (neutralMenu p) (fun _ _ => (0, 0)))
      (cachedHits (neutralMenu p) (fun _ _ => (0, 0))) :=
  folded_cached p _ (fun _ _ h => absurd h (Nat.lt_irrefl 0))

end FittedLoad

namespace BankLoad
open _root_.Uniform2754.LightNumericBill (Payload threeFields)

def cachedInitial (p : Fin 3 → ℕ → Menu) (cache : Fin 3 → ℕ → ℕ × ℕ) : Payload :=
  let f := FittedLoad.neutralMenu p
  threeFields (rawFields f) (FittedLoad.cachedHits f cache)
    (traceAmount f (FittedLoad.cachedTags f cache) threeRows)

theorem cachedInitial_eq (p : Fin 3 → ℕ → Menu) (cache : Fin 3 → ℕ → ℕ × ℕ)
    (ok : ∀ i m, 0 < (cache i m).1 → ∀ n, n < 384 →
      _root_.Uniform2754.LightLiveFit.unpackFast (cache i m).1 (cache i m).2 n =
        FittedLoad.foldedRow (FittedLoad.neutralMenu p) i m n) :
    cachedInitial p cache = initialPayload p := by
  unfold cachedInitial initialPayload
  dsimp only
  rw [FittedLoad.cachedHits_eq _ cache ok, FittedLoad.cachedTags_eq _ cache ok]

theorem cachedInitial_absent (p : Fin 3 → ℕ → Menu) :
    cachedInitial p (fun _ _ => (0, 0)) = initialPayload p :=
  cachedInitial_eq p _ (fun _ _ h => absurd h (Nat.lt_irrefl 0))

#print axioms FittedLoad.folded_cached
#print axioms cachedInitial_eq
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
