import Uniform2754CompletePadded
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

theorem paddingLength {x : Colors.Chart n} (h : x.real g q f d M z) :
    (padded n (runs (rankKey (anon z x).strip))).length = n := by
  have dis : Disjoint (find z .centered) (x.new z) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact Lane.noConfusion ((mem_filter.mp hi).2.symm.trans (mem_filter.mp (mem_inter.mp hj).1).2)
  have u := card_le_univ (participants x.run)
  rw [participants_eq h,card_union_of_disjoint dis,Fintype.card_fin] at u
  simp [padded,runs,rankKey,anon,ribbon]; omega

theorem padding_counts {x : Colors.Chart n} (h : x.real g q f d M z) (r : Run) :
    Fintype.card {i // x.run i = r} =
      Fintype.card {i // runVector n (padded n (runs (rankKey (anon z x).strip))) i = r} := by
  rw [chart_counts h,vector_count _ (paddingLength h)]
  have a := ribbon_nondark h
  simp only [padded,runs,rankKey,List.filter_append,List.length_append]
  by_cases e : r = .dark
  · subst r
    simp [List.filter_eq_nil_iff]
    exact ⟨fun _ m e => a.1 (e ▸ m),fun _ m e => a.2 (e ▸ m)⟩
  simp [e,Ne.symm e]

def rankBody (n : ℕ) (m : Mask) (w : RankWord) : Colors.Body n :=
  ⟨runVector n (padded n w),m,[]⟩

theorem rankBody_eq {t : Colors.Strip}
    (ht : t ∈ strips g q f d M z p σ) :
    t.w.rank = (rankBody n t.mask (runs (rankKey t))).ranks d := by
  obtain ⟨b,hb,rfl⟩ := mem_strips.mp ht
  have real : (chart g d b).real g q f d M z := ⟨b,hb.1,rfl⟩
  let E := fun r => Fintype.equivOfCardEq (padding_counts real r)
  exact ranks_perm (B:=b.Y) (C:=rankBody n b.Y.mask (runs (rankKey (stripOf g d z b))))
    (Equiv.ofFiberEquiv E) (Equiv.ofFiberEquiv_map E) rfl d

#print axioms rankBody_eq

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
