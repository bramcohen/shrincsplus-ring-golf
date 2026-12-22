import Uniform2754CompleteBinBound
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

def fitsSize (n : ℕ) (p : Census) (σ : CarrierAccept.Shape) :=
  p.load ≤ n ∧ σ.1 + σ.2.1 + σ.2.2.2.1 ≤ n ∧
    σ.2.2.1 = p.centers ∧ σ.2.2.2.2.2 ≤ p.b+p.c+p.d

theorem withinSize {b : Bin n} (ok : b.available g q f d M z) :
    fitsSize n b.P (shapeOf (binBlock g d b)) := by
  have law := chartLaw ok
  obtain ⟨ctr,j,l,r,_⟩ := law.2.1
  refine ⟨binLoad ok,?_,ctr.symm,?_⟩
  · have opened := openedCount (x:=chart g d b) (g:=g) (q:=q) (f:=f) (d:=d) (M:=M)
      (z:=z) ⟨b,ok,rfl⟩
    have marks := (markCounts ok).1
    have total := (splitCounts b.M (b.Y.sheet g d)).1
    change (chart g d b).w.k + (chart g d b).w.fresh + (b.Y.stat g d b.M).marks ≤ n
    rw [← opened,← marks]
    change (participants b.Y.run).card + sizeTotal (stampSizes b.M (b.Y.sheet g d)) ≤ n
    rw [total]
    have e : (participants b.Y.run).card = ∑ i,Hybrid.cell i (participants b.Y.run) := by
      simp only [Hybrid.cell,← sum_filter]
      simp
    rw [e,← sum_add_distrib]
    refine CarrierSupply.sumLe fun i => ?_
    have v := oneVisit ok i
    rw [Bin.sheet,splitRead] at v
    exact v
  change (chart g d b).w.returns ≤ (chart g d b).P.b+(chart g d b).P.c+(chart g d b).P.d
  omega

theorem sizedBound (n g q f d : ℕ) (M : Policies) (W : Census → CarrierAccept.Shape → ℚ)
    (nn : ∀ p σ, 0 ≤ W p σ)
    (price : ∀ p σ, fitsSize n p σ → shapeValid σ → wordMenu n g q f M d p σ ≤ W p σ) :
    BinBound (n:=n) g q f d M W := by
  intro z p σ V ok inj
  rcases V.eq_empty_or_nonempty with e | ⟨b,hb⟩
  · rw [e,sum_empty]
    exact nn p σ
  obtain ⟨av,rfl,rfl⟩ := ok b hb
  have v := (chartLaw av).1
  exact (wordBound n g q f d M z _ _ V ok inj).trans
    (price _ _ (withinSize av) ⟨v.1,v.2.1,v.2.2.1⟩)

#print axioms sizedBound

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
