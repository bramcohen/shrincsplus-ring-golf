import HeavySharedDate2752
import HeavyTriangleRate2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RouteDigits

open Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Uniform2754.HighSource

open Contacts Batch Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open JointPrice LargePort
open _root_.Uniform2752.Heavy.Final
open _root_.Alias29.FastEnd
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix (rowFor jointKey)
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.ClosePool.Shared (finish finish_eq)

set_option maxRecDepth 16000

variable (L : Book)

def shortTicks (k : Fin 3) (n : ℕ) (p : Fin 44) (cut : ℕ) :=
  let a := finish k n cut p.val
  let census := CensusIndex.index (rowFor k n p.val) a.1
  let Y := fun z : Cell n => (CensusIndex.read census (jointKey z) : ℚ)
  let due := moment Y (fun d z => shortRate L p n d z.val) (shortTop L p n) (W k n) a.2
  ∑ i : Fin 9, ⌈groups (degrees p n) due i⌉₊

theorem short_ticks (k : Fin 3) (n : ℕ) (p : Fin 44) (cut : ℕ) :
    shortTicks L k n p cut = sharedTicks L k n p cut := by
  have rate_eq : (fun d (z : Cell n) => shortRate L p n d z.val) =
      (fun d (z : Cell n) => fastRate L p n d z.val) :=
    funext fun d => funext fun z => short_eq L p z.property d
  have max_eq : shortTop L p n = fastTop L p n := funext (short_top L p)
  simp only [shortTicks,sharedTicks,rate_eq,max_eq]

theorem final_of_short (ok : L.valid)
    (checks : ∀ k : Fin 3, ∀ u : Fin 17, ∃ cut : ℕ, ∀ t : Fin 8,
      shortTicks L k (u.val+29) ⟨t.val+36,by omega⟩ cut ≤ dateCap k (u.val+29) (t.val+36)) :
    ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      ∀ j ∈ Ico 36 44, W k (i+1) * prob (i+1) (deepAt j k (i+1)) ≤ dateCap k (i+1) j := by
  apply final_of_shared L ok
  intro k u
  obtain ⟨cut,h⟩ := checks k u
  exact ⟨cut,fun t => by rw [← short_ticks]; exact h t⟩

#print axioms short_ticks
#print axioms final_of_short
end RouteDigits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
