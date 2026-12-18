import Uniform2754ChainPrefixProofOpenShape
import Uniform2754ChainPrefixProofOpenDescription
import Uniform2754ChainLateProofPopulation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

open OrbitLimits.Suffix.AnyCut.GapEdges
variable {n j : ℕ} {k : Fin 3} {x : Ticket} (v : Population k n j x)
theorem Population.sideWithReturns {b : Bucket n} {xs zs : List (Cover.Mark (Fin n))} {y g : ℤ}
    (last : j < 34) (hb : history v.H b)
    (e : Cover.Split (firstFrame k x j) (Event.tapes k b) (j+1) y g xs zs)
    (ys : List (Cover.Mark (Fin n))) (sub : ∀ a ∈ ys, a ∈ xs++zs) :
    probability (fun a => history v.H a ∧ shape k (Event.path k x) j ys a) ≤
      probability (history v.H) * 2 * (∏ a ∈ owners ys, v.unit a) * returnPrice ys := by
  let T := owners ys
  have eq : T = (v.R ∩ T) ∪ (v.U ∩ T) ∪ (v.C ∩ T) := by
    ext a
    have m := v.all a
    simp only [mem_inter,mem_union] at m ⊢
    tauto
  let A := fun c => history v.H c ∧ shape k (Event.path k x) j ys c
  obtain ⟨desc,he⟩ : ∃ z : SideDescription k n j x v.H v.base (owners ys) A, z.z = heads ys := by
    refine ⟨⟨v.R ∩ T,v.U ∩ T,v.C ∩ T,heads ys,v.r,v.d,v.inner,y,g,zs,Event.tapes k b,xs,e,
      eq,v.disjoint.mono inter_subset_left inter_subset_left,
      v.separate.mono inter_subset_left (union_subset_union inter_subset_left inter_subset_left),
      ?_,?_,fun a ha => v.valid a (mem_inter.mp ha).1,
      fun a ha => v.site a (mem_inter.mp ha).1 _ (hb a),
      fun a ha => v.unique a (mem_inter.mp ha).1,?_,
      fun a ha => v.untouched a (mem_inter.mp ha).1,
      fun a ha => v.center a (mem_inter.mp ha).1,?_,?_,?_⟩,rfl⟩
    · rw [←eq]
      exact fun a ha => ⟨sub _ (headSpec a ha).1,(headSpec a ha).2.1⟩
    · rw [←eq]
      intro a ha
      have m : (heads ys a).i < 11 := by
        rcases List.mem_append.mp (sub _ (headSpec a ha).1) with h|h
        · exact (Cover.Band.sided e.before _ h).1.1
        exact (Cover.Band.sided e.after _ h).1.1
      omega
    · intro a ha
      have g := (mem_inter.mp ha).1
      exact ⟨(v.valid a g).2.1.trans (Nat.le_add_right _ _),v.stable a g⟩
    · exact fun a ha => ⟨Nat.le_add_right _ _,v.stay a (mem_inter.mp ha).1⟩
    · intro b' z
      refine ⟨z.1,fun a ha => ?_⟩
      have m := z.2 _ (headSpec a ha).1
      rw [(headSpec a ha).2.1] at m
      exact m
    · intro a ha
      simp [datedRate,Population.base,T,ha]
  
  have listed : GapReceipt.Listed (firstFrame k x j) (Event.tapes k b) (j+1) 11 ys := by
    intro z hz
    refine ⟨?_,sideMarker e (sub _ hz)⟩
    rcases List.mem_append.mp (sub _ hz) with h|h
    · exact (Cover.Band.sided e.before _ h).1.1
    exact (Cover.Band.sided e.after _ h).1.1
  have early (a : Fin n) (h : a ∈ owners ys) :
      Exposed k (j+1+(heads ys a).i) (v.H a) := by
    rcases Finset.mem_union.mp (v.all a) with m|m
    · rcases Finset.mem_union.mp m with p|p
      · exact (v.stable a p).later ((v.valid a p).2.1.trans (Nat.le_add_right _ _))
      rw [v.untouched a p]
      intro t _ w y d hy
      unfold Event.owner at *
      simpa only [Wide.owner] using hy
    exact (v.stay a m).later (Nat.le_add_right ..)
  refine le_trans ?_ (sideShape desc listed le_rfl (by omega) (fun a _ => by rw [he]) early)
  exact probMono fun c h => ⟨h,h.2⟩
#print axioms Population.sideWithReturns
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
