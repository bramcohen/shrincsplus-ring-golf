import Uniform2754OrdinaryHistoryProbeTreeMany
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)
    (lo : 36 ≤ t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (R : Finset Probe)

variable [DecidableEq J] (j0 : J)

theorem reduceAll (tot : ∑ i,v i=1) (w : Path) (r : ℕ) (L : List ℕ)
    (nodup : L.Nodup)
    (ok : ∀ u ∈ L,36 ≤ u ∧ u < 44 ∧ slot u ⊆ S)
    (other : ∀ u ∈ L,∀ ys,Probe.later u ys ∉ R) (b : ℚ) :
    reduce r (charge j0 v ranks S w c j r) L R b =
    ∑ U ∈ (group L).powerset,(-1:ℚ)^U.card *
      charge j0 v ranks S w c j r (R ∪ U) b := by
  induction L generalizing R b with
  | nil => simp [reduce,group]
  | cons t L ih =>
    obtain ⟨ht,n⟩ := List.nodup_cons.mp nodup
    obtain ⟨l,g,p⟩ := ok t (List.mem_cons_self ..)
    have k : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S :=
      fun _ h => p (mem_image_of_mem _ h)
    let K := charge j0 v ranks S w c j r
    let A := fun (U V : Finset Probe) (d : ℚ) => K (R ∪ U ∪ V) (b+d)
    rw [reduce,group,parts _ _ (outer L ht)]
    refine Eq.trans (rollCongr t r _
      (fun V d => ∑ U ∈ (group L).powerset,(-1:ℚ)^U.card*A U V d) ?_) ?_
    · intro V hV d
      have o : ∀ u ∈ L,∀ ys,Probe.later u ys ∉ R ∪ V := by
        intro u hu ys h
        rcases mem_union.mp h with e|e
        · exact other u (List.mem_cons_of_mem _ hu) ys e
        obtain ⟨_,_,q⟩ := mem_image.mp (hV e)
        exact ht ((Probe.later.inj q).1.symm ▸ hu)
      rw [ih _ n (fun u hu => ok u (List.mem_cons_of_mem _ hu)) o]
      apply sum_congr rfl
      intro U _
      simp only [A,K,union_right_comm R V U]
    rw [rollSum (K:=A)]
    apply sum_congr rfl
    intro U hU
    have o : ∀ ys,Probe.later t ys ∉ R ∪ U := by
      intro ys h
      rcases mem_union.mp h with e|e
      · exact other t (List.mem_cons_self ..) ys e
      exact ht ((groupMember L ys).mp (mem_powerset.mp hU e)).1
    have f := replaceOne v ranks c j l g k (R ∪ U) j0 tot w r o b
    unfold slot
    rw [familySum]
    simp only [A,K,union_assoc] at f ⊢
    rw [f]
#print axioms reduceAll
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
