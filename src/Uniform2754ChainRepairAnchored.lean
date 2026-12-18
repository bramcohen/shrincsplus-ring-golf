import Uniform2754ChainRepairTerminal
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

namespace Plan
variable {q z j : ℕ} {b : Bucket n} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)

theorem extractAnchored (l : B=28 ∨ B=32) (p : d.permit s x b) (hq : n ≤ q)
    (v : Wave.valid q z) :
    ∃ (a : ↥s ↪ Fin n) (T : Finset (Fin n)), pinned36 k x b T ∧
      Wide.Repair.Pays (fun ys => viable q z B k x b ys ∧ ∃ u, d.paid B x b (used B k x b T ys) u a)
        (shares q z B k x b) := by
  obtain ⟨h,a,ha⟩ := d.serveFull p
  obtain ⟨T,t,e⟩ := anchor h
  obtain ⟨L,lv,sm⟩ := viablePays (B:=B) h hq v
  refine ⟨a,T,e,L,?_,sm⟩
  intro ys hy
  obtain ⟨u,c⟩ := lv ys hy
  have val (j) (hj : j ∈ used B k x b T ys) :
      visible B (Event.path k x) (Event.path k (b j)) := by
    rcases mem_union.mp hj with h₁|h₁
    · rcases mem_union.mp h₁ with z|z
      · exact captured e (by omega) j z
      exact paidVisible (by omega) (by decide) u.1 z
    have r := u.2
    split at h₁
    · rename_i eq
      rw [if_pos eq] at r
      exact paidVisible eq.le (by decide) r h₁
    simp at h₁
  have aux (j : Fin n) : ∃ w,j ∈ used B k x b T ys →
      allowed B w ∧ visit k B ⟨(Event.path k x).site B,false⟩ w (b j) := by
    by_cases hj : j ∈ used B k x b T ys
    · obtain ⟨w,h⟩ := read (by omega) (val j hj)
      exact ⟨w,fun _ => h⟩
    exact ⟨⟨0,0,[]⟩,fun e => (hj e).elim⟩
  choose w hw using aux
  exact ⟨⟨u,w,t.mono (subset_union_left.trans subset_union_left),h,hw,ha⟩,c⟩
#print axioms extractAnchored
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

