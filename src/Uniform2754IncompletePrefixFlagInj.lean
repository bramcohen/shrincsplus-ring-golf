import Uniform2754IncompletePrefixPairFlags
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Layout
variable {l : List Spot} {s : Finset Spot}

theorem flagOrigin (ok : GapEdges.legal l s) {u : Spot} (hu : u ∈ chosen l s) :
    ∃ z ∈ s, ∃ b : Bool, edgeFlag u = (b,decide (z.2 < 512)) ∧
      u = if b then z else GapEdges.fromTile l s z := by
  rcases mem_union.mp hu with src|ret
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp src
    obtain ⟨age,_,side⟩ := ok.2.2 z hz
    exact ⟨z,hz,false,(edgeDirection age side).1,rfl⟩
  obtain ⟨age,_,side⟩ := ok.2.2 u ret
  exact ⟨u,ret,true,(edgeDirection age side).2,rfl⟩

theorem flagInj (ok : GapEdges.legal l s) (pair : paired l s) :
    Set.InjOn edgeFlag (chosen l s : Set Spot) := by
  intro u hu v hv eq
  obtain ⟨z,hz,b,e,r⟩ := flagOrigin ok hu
  obtain ⟨w,hw,c,f,t⟩ := flagOrigin ok hv
  rw [e,f] at eq
  obtain ⟨rfl,d⟩ := Prod.mk.inj eq
  have same : z = w := pair.2 hz hw d
  subst w
  exact r.trans t.symm

theorem recoverReturns (ok : GapEdges.legal l s) :
    (chosen l s).filter (fun z => z.1 = 10) = s := by
  ext z
  constructor
  · intro h
    obtain ⟨hz,age⟩ := mem_filter.mp h
    rcases mem_union.mp hz with src|ret
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp src
      exact False.elim ((ok.2.2 u hu).2.2.1.ne age)
    exact ret
  intro hz
  exact mem_filter.mpr ⟨mem_union.mpr (Or.inr hz),(ok.2.2 z hz).1⟩

#print axioms flagInj
#print axioms recoverReturns
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
