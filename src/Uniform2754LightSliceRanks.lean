import Uniform2754LightRankBins
import Uniform2754LightRankLimbs

/-! UNTESTED. The sixteen fixed-split words can be reused for all
ranks and all masks. No table of catalogue limbs is required. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Bands.Cohorts.ChainRim
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open _root_.Uniform2754.ChainRimPack (cell)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
namespace FeeArrays

def sliceWords (s p y : ℕ) (x : Fin 16) :=
  RankSlice.packed (HistU16B8N1.catalogue x) s (p-y) y

def sliceLimbs (s p y c : ℕ) : Limbs :=
  fun n x _ => wordLimb (sliceWords s p y x) c * (n.choose y * (n-y).choose (p-y))

def sliceRanks : RankRows :=
  fun s v p y c => ranks (sliceLimbs s p y c) s v p y c

theorem sliceRanks_eq (q : ℕ) (hq : q ≤ 28)
    (s v p y : ℕ) (hv : v < 16) (hp : p ≤ 25) (hy : y ≤ p) (hn : s+p ≤ q)
    (c : ℕ) (hc : c ≤ s+p) :
    sliceRanks s v p y c = directRank (2^500) s (LightMaskList.maskOf v) p y c := by
  let all : Limbs := fun n x i => wordLimb ((HistU16B8N1.catalogue x).read false n) i
  have same (x : Fin 16) :
      sliceLimbs s p y c (s+p) x (c+cell (s+p) (p-y) y) =
        wordLimb ((HistU16B8N1.catalogue x).read false (s+p)) (c+cell (s+p) (p-y) y) :=
    RankSlice.limb _ (HistU16B8N1.checked x) (Or.inr rfl)
      (hn.trans hq) (show s+(p-y)+y=s+p by omega) hc
  rw [← ranks_eq q all (fun _ _ _ _ _ => rfl) s v p y hv hp hy hn c hc]
  simp only [sliceRanks, ranks]
  rw [mix_eq _ _ _ _ same, mix_eq all _ _ _ (fun _ => rfl)]

#print axioms sliceRanks_eq
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
