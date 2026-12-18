import Uniform2754HighSourceOrbitApart
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 18000

variable (a w : Path)
def ready (t : ℕ) : Prop := ∃ j,1≤j ∧ j≤t ∧ leave (a.site j) (w.site j)
def narrow (t : ℕ) : Prop := ∃ j,1≤j ∧ j≤t ∧ apart (a.site j) (w.site j) 1

theorem nearReady {t j : ℕ} {r : ℤ} (h : closeTo (a.site j) (w.site j) r)
    (low : 1≤j) (top : j≤t) (small : r≤2) (last : a.site t≠w.site t) :
    ready a w t := by
  induction t,top using Nat.le_induction with
  | base =>
    obtain ⟨d,l,u,m⟩ := h
    exact ⟨j,low,le_rfl,Or.inl ⟨⟨d,by omega,by omega,m⟩,last⟩⟩
  | succ t le ih =>
    by_cases eq : a.site t=w.site t
    · refine ⟨t+1,by omega,le_rfl,Or.inl ⟨?_,last⟩⟩
      rw [Path.follows,Path.follows,eq]
      obtain ⟨d,l,u,m⟩ := nearChild (samePoint (w.site t)) (a.dir t) (w.dir t)
      exact ⟨d,by omega,by omega,m⟩
    obtain ⟨s,x,y,z⟩ := ih eq
    exact ⟨s,x,by omega,z⟩

theorem ownerNarrow {t : ℕ} (start : a.site 0=w.site 0) (stop : a.site t≠w.site t) :
    narrow a w t := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    by_cases eq : a.site t=w.site t
    · refine ⟨t+1,by omega,le_rfl,?_,stop⟩
      rw [Path.follows,Path.follows,eq]
      exact nearChild (samePoint (w.site t)) _ _
    obtain ⟨s,x,y,z⟩ := ih eq
    exact ⟨s,x,by omega,z⟩

theorem directNarrow {j t : ℕ} (visit : a.site (j+1)=Sibling w j) (le : j<t) :
    narrow a w t := by
  refine ⟨j+1,by omega,by omega,?_,?_⟩
  · rw [visit,Sibling,Path.follows]
    exact nearChild (samePoint (w.site j)) _ _
  rw [visit,Sibling,Path.follows]
  exact (stepDiff _ _).symm

theorem siblingDiff (j : ℕ) :
    offset (w.site (j+1)) (Sibling w j) (2*(w.dir j).toNat-1) := by
  rw [Path.follows,Sibling]
  unfold offset Geometry.same
  cases b : w.dir j <;> simp [step] <;> omega

theorem narrowReady {t : ℕ} (h : narrow a w t) : ready a w t := by
  obtain ⟨j,p,q,⟨d,l,u,m⟩,ne⟩ := h
  exact ⟨j,p,q,Or.inl ⟨⟨d,by omega,by omega,m⟩,ne⟩⟩

theorem sameSibling {j : ℕ} (h : Sibling a j=Sibling w j) :
    closeTo (a.site (j+1)) (w.site (j+1)) 2 := by
  refine ⟨2*((a.dir j).toNat:ℤ)-2*(w.dir j).toNat,?_,?_,?_⟩
  · cases a.dir j <;> cases w.dir j <;> decide
  · cases a.dir j <;> cases w.dir j <;> decide
  have u := siblingDiff a j
  have v := siblingDiff w j
  rw [h] at u
  unfold offset Geometry.same at *
  omega

theorem pairReady {j t : ℕ} {c : Bool} (h : Pair (a.site (j+1)) (step (Sibling w j) c))
    (le : j+1<t) (last : a.site t≠w.site t) : ready a w t := by
  by_cases eq : a.site (j+1)=Sibling w j
  · exact narrowReady a w (directNarrow a w eq (by omega))
  have al : AliasSite (a.site (j+1)) (Sibling w j) := by
    rcases h with h|h <;> exact aliasNeeded eq h.symm
  have diff : outer (a.site (j+1)) (w.site (j+1)) ∨ AliasSite (a.site (j+1)) (w.site (j+1)) := by
    have d := siblingDiff w j
    clear h eq last le
    unfold AliasSite outer offset Geometry.same at *
    cases e : w.dir j <;> rw [e] at d <;> simp only [Bool.toNat_true,Bool.toNat_false] at d <;> omega
  rcases diff with h|h
  · exact ⟨j+1,by omega,le.le,Or.inr h⟩
  apply nearReady a w (j:=j+1+1) (r:=2) _ (by omega) le le_rfl last
  rw [Path.follows a (j+1),Path.follows w (j+1)]
  rcases h with h|h
  · refine ⟨-1+((a.dir (j+1)).toNat:ℤ)-(w.dir (j+1)).toNat,?_,?_,?_⟩
    · cases a.dir (j+1) <;> cases w.dir (j+1) <;> decide
    · cases a.dir (j+1) <;> cases w.dir (j+1) <;> decide
    unfold Geometry.same at *
    simp only [step]
    omega
  refine ⟨1+((a.dir (j+1)).toNat:ℤ)-(w.dir (j+1)).toNat,?_,?_,?_⟩
  · cases a.dir (j+1) <;> cases w.dir (j+1) <;> decide
  · cases a.dir (j+1) <;> cases w.dir (j+1) <;> decide
  unfold Geometry.same at *
  simp only [step]
  omega
#print axioms pairReady
#print axioms sameSibling
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
