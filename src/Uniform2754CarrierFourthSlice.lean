import Uniform2754CarrierFourthColumn
import Uniform2754CarrierFourthDegree

/-! Collect the disjoint bands at fixed center count, load and demand
interval. The packed incoming column vanishes above the residual load. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
open Finset Polynomial TwoPool _root_.Uniform2754.CarrierThird
noncomputable section
set_option maxHeartbeats 1600000

def states (i h lo hi : ℕ) :=
  (bands h lo hi).toFinset.biUnion (targets i h)

theorem mem_states (i h lo hi : ℕ) (p : Census) :
    p ∈ states i h lo hi ↔ p.centers=i ∧ p.load=i+h ∧
      lo ≤ Moments.demand p ∧ Moments.demand p ≤ hi := by
  simp only [states,mem_biUnion,List.mem_toFinset,bands,List.mem_filter,
    List.mem_range,decide_eq_true_eq,mem_targets,slice,band,Census.load,Moments.demand]
  constructor
  · rintro ⟨a,⟨ha,hlo,hhi⟩,hc,he,hd⟩
    exact ⟨hc,by omega,by omega,by omega⟩
  · rintro ⟨hc,hl,hlo,hhi⟩
    exact ⟨p.a,⟨by omega,by omega,by omega⟩,hc,rfl,by omega⟩

theorem collect (i h : ℕ) (as : List ℕ) (nd : as.Nodup) (f : Census → ℚ) :
    (∑ p ∈ as.toFinset.biUnion (targets i h), f p) =
      (as.map fun a => ∑ p ∈ targets i h a, f p).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have dis : Disjoint (targets i h a) (as.toFinset.biUnion (targets i h)) := by
      refine disjoint_left.mpr fun p hp hq => ?_
      obtain ⟨b,hb,hb'⟩ := mem_biUnion.mp hq
      have eq := ((mem_targets i h a p).mp hp).2.1.symm.trans
        ((mem_targets i h b p).mp hb').2.1
      exact (List.nodup_cons.mp nd).1 (eq.symm ▸ List.mem_toFinset.mp hb)
    have union : (a::as).toFinset.biUnion (targets i h) =
        targets i h a ∪ as.toFinset.biUnion (targets i h) := by
      ext p
      simp [mem_biUnion]
    rw [union,sum_union dis,ih (List.nodup_cons.mp nd).2,
      List.map_cons,List.sum_cons]

theorem column_states (T : Table) (i h lo hi t x : ℕ) :
    (column (project (states i h lo hi) T) t).coeff x = tableMoment T i h lo hi t x := by
  rw [read_column,project_coeff,states,collect i h (bands h lo hi) (List.nodup_range.filter _)]
  simp only [tableMoment,project_coeff]

theorem outside (T : Table) (i h lo hi t x : ℕ) (big : h < x+t) :
    tableMoment T i h lo hi t x = 0 := by
  rw [← column_states,read_column,project_coeff]
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨hc,hl,_⟩ := (mem_states i h lo hi p).mp hp
  unfold Census.load at hl
  unfold moment
  rw [moments_bound p.a p.b p.c p.d x t (by omega),mul_zero]

#print axioms outside
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
