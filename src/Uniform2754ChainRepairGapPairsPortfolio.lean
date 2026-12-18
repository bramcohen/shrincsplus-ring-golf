import Uniform2754ChainRepairGapPairsCensus
import Uniform2754ChainRepairGapSiteCap
import Uniform2754ChainRepairGapPairsPaid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open AnyCut.Grouped
variable {j : ℕ} {i : Fin 63} {J : Type} (F : Roster n k j i J)

def geometry := geom F (0,[])
def priceRow (M : ℕ → ℚ) (T : Finset Layout) (b : Layout → ℕ → Spot → ℚ) (k : ℕ) :=
  ∑ s∈T,matchedPrice (geom F s) M (Grouped.ceiling (geom F s) (b s)) k

def firstPrice (M : ℕ → ℚ) (T : Finset Layout) := ∑ s∈T,carried (geom F s) M

def portfolio (M : ℕ → ℚ) (R : ℕ) (T : Finset Layout) (b : Layout → ℕ → Spot → ℚ)
    (V : Finset Spot → ℚ) (p : ℚ) :=
  (∑ k∈Icc 2 n,priceRow F M T b k * deposits (geometry F) R V k) + firstPrice F M T * p

theorem unfolded (M : ℕ → ℚ) (R : ℕ) (T : Finset Layout) (b : Layout → ℕ → Spot → ℚ)
    (V : Finset Spot → ℚ) (p : ℚ) (z : ∀ h,n < h → M h=0)
    (lg : 4*(R:ℤ) ≤ F.w.width*size F.w.depth) :
    (∑ s∈T,sharpPrice (geom F s) M R (Grouped.ceiling (geom F s) (b s)) V p) =
      portfolio F M R T b V p := by
  have eq (s : Layout) := Grouped.regroup (geom F s) M R (Grouped.ceiling (geom F s) (b s)) V p n z
    F.w.inside lg
  simp_rw [eq]
  rw [sum_add_distrib,sum_comm,portfolio,firstPrice,sum_mul]
  refine congrArg (fun x => x + _) ?_
  refine sum_congr rfl fun r _ => ?_
  rw [priceRow,sum_mul]
  rfl

theorem reduced {M : ℕ → ℚ} {R : ℕ} {T : Finset Layout} {l : ℕ}
    {b : Layout → ℕ → Spot → ℚ} {V : Finset Spot → ℚ} {p q : ℚ}
    (z : ∀ h,n < h → M h=0) (lg : 4*(R:ℤ) ≤ F.w.width*size F.w.depth)
    (nn : ∀ s∈T,∀ k u,0 ≤ b s k u)
    (site : ∀ s∈smallSets (geometry F) R,Plan.localPrice n j l s (V s))
    (pos : ∀ s∈smallSets (geometry F) R,0 ≤ V s)
    (bill : portfolio F M R T b V p ≤ q) :
    ∃ W : Layout → ℚ,(∀ s∈T,SharpAt (geom F s) n j l R M p (W s)) ∧ (∑ s∈T,W s) ≤ q := by
  refine ⟨fun s => sharpPrice (geom F s) M R (Grouped.ceiling (geom F s) (b s)) V p,?_,
    (unfolded F M R T b V p z lg).le.trans bill⟩
  intro s hs
  exact ⟨_,V,ceilingNN (geom F s) (nn _ hs),
    fun _ m _ _ => topSites _ (mem_powerset.mp (mem_filter.mp m).1) _,site,pos,le_rfl⟩
#print axioms reduced
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

