import Uniform2754CompleteRunSupport
import Uniform2754CompleteRunCount
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

def wordsFor (c : Bool) : ℕ → Finset (List Run)
  | 0 => {[]}
  | k+1 => (choicesFor c ×ˢ wordsFor c k).image fun v => v.1 :: v.2

theorem wordsFor_mem (c : Bool) (l : List Run) (ok : ∀ r ∈ l, r ∈ choicesFor c) :
    l ∈ wordsFor c l.length := by
  induction l with
  | nil => simp [wordsFor]
  | cons r rs ih =>
    rw [List.length_cons,wordsFor]
    exact mem_image.mpr ⟨(r,rs), mem_product.mpr ⟨ok _ List.mem_cons_self,
      ih fun _ h => ok _ (List.mem_cons_of_mem _ h)⟩,rfl⟩

def rankSupport (σ : CarrierAccept.Shape) : Finset RankWord :=
  (wordsFor true σ.1 ×ˢ wordsFor false σ.2.1).filter fun w =>
    ((w.1 ++ w.2).filter keepRun).length = σ.2.2.1

theorem rankSupport_mem {t : Colors.Strip} (h : t ∈ strips g q f d M z p σ) :
    runs (rankKey t) ∈ rankSupport σ := by
  rw [← (strip_spec h).1]
  obtain ⟨b,hb,rfl⟩ := mem_strips.mp h
  have real : (chart g d b).real g q f d M z := ⟨b,hb.1,rfl⟩
  obtain ⟨a,e⟩ := ribbon_choices real
  have cen : (stripOf g d z b).centers.length = (chart g d b).w.k := by
    have eq := congrArg Rolling.Census.centers (chartLaw hb.1).2.2.1
    change (chart g d b).w.k = (census z).centers at eq
    rw [eq]
    change (ribbon (chart g d b).run (find z .centered)).length = _
    simpa [ribbon,census] using findCard z .centered
  have fr : (stripOf g d z b).fresh.length = (chart g d b).w.fresh := by
    simpa [stripOf,anon,ribbon] using
      (mem_powersetCard.mp (fresh_size real)).2
  refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,survivors hb.1⟩
  · change (stripOf g d z b).centers ∈ wordsFor true (chart g d b).w.k
    rw [← cen]
    exact wordsFor_mem true _ a
  change (stripOf g d z b).fresh ∈ wordsFor false (chart g d b).w.fresh
  rw [← fr]
  exact wordsFor_mem false _ e

#print axioms rankSupport_mem

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
