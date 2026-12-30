import HeavyStreamDate2752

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
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.ClosePool.Stream (result result_eq)

set_option maxRecDepth 16000

variable (L : Book)

def fusedTicks (k : Fin 3) (n : ℕ) (p : Fin 44) (cut : ℕ) :=
  let a := result k n cut p.val
  let census := CensusIndex.index (rowFor k n p.val) a.1
  let Y := fun z : Cell n => (CensusIndex.read census (jointKey z) : ℚ)
  let due := moment Y (fun d z => shortRate L p n d z.val) (shortTop L p n) (W k n) a.2
  ∑ i : Fin 9, ⌈groups (degrees p n) due i⌉₊

theorem fused_eq (k : Fin 3) (n : ℕ) (p : Fin 44) (cut : ℕ) (lo : 36 ≤ p.val) :
    fusedTicks L k n p cut = streamTicks L k n p cut := by
  unfold fusedTicks
  rw [result_eq k n cut lo p.isLt]
  rfl

theorem final_of_fused (ok : L.valid)
    (checks : ∀ k : Fin 3, ∀ u : Fin 17, ∃ cut : ℕ, ∀ t : Fin 8,
      fusedTicks L k (u.val+29) ⟨t.val+36,by omega⟩ cut ≤ dateCap k (u.val+29) (t.val+36)) :
    ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      ∀ j ∈ Ico 36 44, W k (i+1) * prob (i+1) (deepAt j k (i+1)) ≤ dateCap k (i+1) j := by
  apply final_iff.mpr
  intro k u t
  obtain ⟨cut,h⟩ := checks k u
  have ht := h t
  rw [fused_eq L k (u.val+29) ⟨t.val+36,by omega⟩ cut (by dsimp; omega)] at ht
  rw [← late_exact _ _ _ (by omega)]
  exact (streamTicks_bound (p:=⟨t.val+36,by omega⟩) L ok (by omega : u.val+29 ≤ 45) k
    (by omega : 0 < u.val+29) (by dsimp; omega) cut).trans (Nat.cast_le.mpr ht)

#print axioms fused_eq
#print axioms final_of_fused
end RouteDigits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
