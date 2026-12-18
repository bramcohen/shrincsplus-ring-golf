import Uniform2754OutsideTripleEdgeVisitBound
import Uniform2754OrdinaryHistoryAdmission
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
open Contacts Batch Finset Uniform2754.HighSource Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000

def expected (f : FrameOf) (c : ℕ) (z : ℤ) : Site :=
  let a := size c * f.site.val
  let v := if f.reverse then a+(size c-1)-z else a+z
  ⟨(v%2049).toNat,by omega⟩

theorem expectedEq {f : FrameOf} {c : ℕ} {z : ℤ} {s : Site} (h : f.atSite c s z) :
    s=expected f c z := by
  apply Fin.ext
  simp only [FrameOf.atSite,orient,Geometry.same] at h
  unfold expected
  dsimp only
  split_ifs at h ⊢ <;> omega

variable {k : Fin 3} {j n : ℕ} {r : Ticket} {v : Names n} {i : Fin n}

def marker (k : Fin 3) (j : ℕ) (r : Ticket) (c : ℕ) (x : ℤ) : ℕ × Site :=
  (j+1+c,expected (firstFrame k r j) c (1024+x))

def pin (k : Fin 3) (j : ℕ) (r : Ticket) (v : Names n) (i : Fin n) : Trace :=
  if i=v.2 0 then [marker k j r (Triple.far v.1) 0] else
  if i=v.2 1 then [marker k j r 1 1] else
  if i=v.2 2 then [marker k j r (Triple.near v.1) (size (Triple.near v.1))] else []

theorem assignedSeen {x : Ticket} (h : assigned k j r v i x) :
    seen k (pin k j r v i) x := by
  unfold pin
  split_ifs with q w u
  · simpa only [seen,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
      using! (expectedEq (h.1 q).2.2)
  · simpa only [seen,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
      using! (expectedEq (h.2.1 w).2.2)
  · simpa only [seen,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
      using! (expectedEq (h.2.2 u).2.2)
  simp [seen]

def appendable (j : ℕ) (E : Trace) :=
  ∀ L, valid L → time L ≤ j → valid (E ++ L) ∧ time (E ++ L) ≤ 33

theorem pinBound (k : Fin 3) (r : Ticket) (v : Names n) (hj : j≤27) (i : Fin n) :
    appendable j (pin k j r v i) := by
  intro L e u
  have s := (shapes v.1).1
  have a := (shapes v.1).2.1
  unfold pin
  have one (c : ℕ) (z : ℤ) (b : c ≤ 1) :
      valid ([marker k j r c z] ++ L) ∧ time ([marker k j r c z] ++ L) ≤ 33 := by
    change ((j+1+c≤46 ∧ time L ≤ j+1+c ∧ valid L) ∧ j+1+c ≤ 33)
    exact ⟨⟨by omega,by omega,e⟩,by omega⟩
  split_ifs
  · exact one _ _ s
  · exact one _ _ le_rfl
  · exact one _ _ a
  · exact ⟨e,u.trans (by omega)⟩

#print axioms assignedSeen
#print axioms pinBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
