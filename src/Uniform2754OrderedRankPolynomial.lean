import Uniform2754OrderedWordCounts
import Uniform2754OrderedRankSign
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.WordPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ} (j : Fin 11) (Y : Fin n → Run)


open Colors CarrierFinite

open Rolling CarrierAccept
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}

def words (central : Bool) : ℕ → Finset (List Run)
  | 0 => {[]}
  | k+1 => (pool central ×ˢ words central k).image fun x => x.1 :: x.2

theorem inWords (central : Bool) (L : List Run) (ok : ∀ r∈L,r∈pool central) :
    L ∈ words central L.length := by
  induction L with
  | nil => simp [words]
  | cons a l ih =>
    rw [List.length_cons,words]
    exact mem_image.mpr ⟨(a,l),mem_product.mpr ⟨ok a List.mem_cons_self,
      ih (fun r hr => ok r (List.mem_cons_of_mem a hr))⟩,rfl⟩

def wordSet (σ : CarrierAccept.Shape) : Finset RankWord :=
  (words true σ.1 ×ˢ words false σ.2.1).filter fun W =>
    (W.1.map survival).sum + (W.2.map survival).sum = σ.2.2.1

theorem supported (h : t ∈ strips g q f d M z p σ) :
    runs (rankKey t) ∈ wordSet σ := by
  obtain ⟨b,⟨av,_,rfl⟩,rfl⟩ := mem_strips.mp h
  have real : (chart g d b).real g q f d M z := ⟨b,av,rfl⟩
  have l := inWords _ _ (centerPool real)
  have r := inWords _ _ (freshPool real)
  rw [centerLen real] at l
  rw [freshLen real] at r
  exact mem_filter.mpr ⟨mem_product.mpr ⟨l,r⟩,finishCount real⟩

def rankPoly (σ : CarrierAccept.Shape) (m : CarrierFinite.Mask) :
    CarrierFinite.Polynomial RankWord :=
  ⟨wordSet σ,rankCoeff j σ m,fun W _ => rankNN j W m⟩

theorem rankBound (time : 4*j.val=d) (h : t∈strips g q f d M z p σ) :
    runs (rankKey t) ∈ (rankPoly j σ t.mask).support ∧
    rankFee σ (rankKey t) ≤ (rankPoly j σ t.mask).coeff (runs (rankKey t)) :=
  ⟨supported h,(rankExact j time h).le⟩
#print axioms rankBound
end Coins.Account.WordPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
