import Uniform2752InteriorJointEdges
import Uniform2752InteriorJointEnds

/-! JointCounts2752. Spill bounds and conservation on actual trace edges. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Sites
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur Helpers
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2752.Spill (hits)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
noncomputable section
variable {k : Fin 3} {q : ℕ} {a : Bucket q} {r : Ticket}

def exitCap (k : Fin 3) (c : Case) (b : ℕ) :=
  if h : b < 9 then c.2.1 + extra k ⟨b,h⟩ else 33

theorem centersLimit (hq : q ≤ 28) (ok : Helpers.A k q a r) (b : Fin 12) :
    (centersAt k a r (4*b.val)).card ≤ Dated.before b.val := by
  unfold Dated.before
  split
  · exact (card_le_univ _).trans (by simpa using hq)
  split
  · rename_i one
    have eq : centersAt k a r (4*b.val) = hits (B₂ k q r) a := by
      rw [one]
      ext i
      simp [centersAt,hits,B₂]
    rw [eq]
    exact le_of_not_gt fun h => ok (.inr (.inl h))
  · let i : Fin 10 := ⟨b.val-2,by omega⟩
    have eq : centersAt k a r (4*b.val) = hits (B₃ k q r i) a := by
      have time : 4*b.val = 8+4*i.val := by dsimp [i]; omega
      rw [time]
      ext j
      simp only [centersAt,hits,B₃,mem_filter,mem_univ,true_and]
    rw [eq]
    exact le_of_not_gt fun h => ok (.inr (.inr (.inl ⟨i,h⟩)))

theorem measuredFlow (hq : q ≤ 28) (ok : Helpers.A k q a r) (y : Desc k q)
    (c : Case) (i : Fin 11) (key : (descKey (measured hq a r y)).Matches selected k q c) :
    let t := measured hq a r y
    (t.blockCenters i.castSucc).val ≤ Dated.before i.val ∧
    (t.blockCenters i.succ).val ≤ Dated.before (i.val+1) ∧
    ∃ arr ≤ 14, ∃ out ≤ exitCap k c i.val,
      (t.blockCenters i.castSucc).val + arr = out + (t.blockCenters i.succ).val := by
  let t := measured hq a r y
  have left : (t.blockCenters i.castSucc).val ≤ Dated.before i.val :=
    centersLimit hq ok i.castSucc
  have right : (t.blockCenters i.succ).val ≤ Dated.before (i.val+1) :=
    centersLimit hq ok i.succ
  have bal : (t.blockCenters i.castSucc).val + (arrivals k a r (4*i.val) 4).card =
      (t.blockExits i).val + (t.blockCenters i.succ).val :=
    measured_counts hq y i
  have h := block_limit ok i
  refine ⟨left,right,_,h,(t.blockExits i).val,?_,bal⟩
  unfold exitCap
  split
  · rename_i early
    have bound : adjusted k (exits9 t) ≤ c.2.1 := key.2.2.2
    exact adjusted_le.mp bound ⟨i.val,early⟩
  · unfold Dated.before at left
    split_ifs at left <;> omega

theorem edgeCounts (S : Source k q) (c : Case) (b : ℕ) (s x : State)
    (live : EdgeLive (supported S.family c) b s x) :
    s.2.2.1.val ≤ Dated.before b ∧ x.2.2.1.val ≤ Dated.before (b+1) ∧
    ∃ arr ≤ 14, ∃ out ≤ exitCap k c b, s.2.2.1.val + arr = out + x.2.2.1.val := by
  obtain ⟨u,⟨t,mem,a,r,nz⟩,i,rfl,rfl,rfl⟩ := live
  obtain ⟨member,eq⟩ := mem_filter.mp mem
  have key : (descKey t).Matches selected k q c := (mem_filter.mp member).2
  subst u
  have first : (enter (trace c t) i).2.2.1 = t.blockCenters i.castSucc :=
    (trace_vertex t c i.castSucc).2.2
  rw [first]
  unfold Family.mass at nz
  split at nz
  · rename_i event
    obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero nz
    have filled : fill (S.family.data a r).base (S.family.data a r).wit p = t := by
      by_contra ne
      exact hp (if_neg ne)
    subst t
    exact measuredFlow S.size event.2 (S.get a r).raw c i key
  · exact (nz rfl).elim

#print axioms centersLimit
#print axioms measuredFlow
#print axioms edgeCounts
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
