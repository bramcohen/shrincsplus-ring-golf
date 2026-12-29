import Uniform2752ReaderStatusFibres
import ReaderReplica2752

/-! Keep an arbitrary finite common record outside. The source is a
replica indexed by the full fibre of this record. Additional indices
can change the physical result without changing the record. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW OracleComp
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {A J T : Type} [Fintype T] [DecidableEq T]
    {p : ProbComp A} (u : Replica p) (status : u.I → T)

abbrev ByStatus (ij : u.I × J) := {w // status w = status ij.1}

instance byStatus_nonempty (ij : u.I × J) : Nonempty (ByStatus u status ij) :=
  ⟨⟨ij.1,rfl⟩⟩

theorem byStatus_places :
    Places (ByStatus (J := J) u status) (fun _ _ c => u.out c.val) p := by
  intro j f nn
  rw [u.mean f nn]
  exact congrArg (fun x : ℚ => ENNReal.ofReal (x : ℝ))
    (mean_by_status status (fun w => f (u.out w))).symm

omit [Fintype T] [DecidableEq T] in
theorem byStatus_stable (good : J → A → Prop) (keep : T → Prop)
    (fixed : ∀ j w, good j (u.out w) ↔ keep (status w))
    (i : u.I) (j : J) (c : ByStatus u status (i,j)) :
    good j (u.out c.val) ↔ keep (status i) := by
  rw [fixed, c.property]

end
end Uniform2752.Machine.Completion
