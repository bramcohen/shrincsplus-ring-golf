import TwinCDF
import FlowPacked
namespace Short2755.Primary.Trio.Track.Block.Flow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

variable (s : ℕ) (hs : 0 < s) (q : ℕ) (b : Bool) (f : ℕ → Curve)
variable (t : Fin 14) (k r : ℕ) (e : ℕ → ℕ) (a : ℕ → ℕ → ℤ)

def passes (l : ℕ) (F : ℚ → Vec → Signs → ℚ) :=
  ∀ i<256, i ≠ 0 → ∀ x : Fin (l+1), (∑ n ∈ range (l+1), (a n i:ℚ) * (x.val:ℚ)^n) =
    rankBuckets t (differenceAt (F x.val)) i

theorem ordinaryShift (hk : k+r≤q)
    (ok : passes t a (k+r) (fun x => evalCDF x t b k r))
    (n : ℕ) (hn : n≤k+r) (credit : Bool) (d : ℕ) :
    (canonical s hs q b (amplified e (pulseKernel q b)) f).shift credit t k r n d =
      packed s t k r e 52 (a n) credit d := by
  apply packedExact _ _ _ _ _ _ _ _ _ _ _ _ _ le_rfl
  intro j
  rw [binnedEdge _ _ _ _ _ _ _ hk]
  congr 1
  apply sum_congr rfl
  intro i hi
  by_cases z : i=0
  · subst i; norm_num [locate,jump]
  have eq := certifyCounts t b k r i (fun u => a u i) (ok i (mem_range.mp hi) z) n hn
  rw [eq]

theorem twinShift (hk : k+r≤q)
    (ok : passes t a q (fun x => Sibling.evalCDF x t b q k r))
    (n : ℕ) (hn : n≤k+r) (credit : Bool) (d : ℕ) :
    (canonical s hs q b (amplified e (Sibling.pulseKernel q b)) f).shift credit t k r n d =
      packed s t k r e 52 (a n) credit d := by
  apply packedExact _ _ _ _ _ _ _ _ _ _ _ _ _ le_rfl
  intro j
  rw [Sibling.binnedEdge _ _ _ _ _ _ _ hk]
  congr 1
  apply sum_congr rfl
  intro i hi
  by_cases z : i=0
  · subst i; norm_num [locate,jump]
  have eq := Sibling.certifyCounts t b q k r i (fun u => a u i) hk (ok i (mem_range.mp hi) z) n hn
  rw [eq]

#print axioms ordinaryShift
#print axioms twinShift
end
end Short2755.Primary.Trio.Track.Block.Flow
