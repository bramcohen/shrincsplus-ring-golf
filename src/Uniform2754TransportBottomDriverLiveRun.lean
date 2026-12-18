import Uniform2754TransportBottomDriverLiveSteps
import Uniform2754TransportBottomDriverRecoveredStates
namespace Uniform2754.Compiler.Channel.Live
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig State Cache)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame.Counter92 (Salt)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option exponentiation.threshold 10000
variable {b c f : CoreState} {s : State} (d : Dig) (r : Salt) (m : Message)

theorem run_later (p : Script) (n L : ℕ) {y} (h : y ∈ support (run d p n L s)) :
    Later s.core y.core := by
  induction n generalizing s p L with
  | zero =>
    cases p <;> simp only [run,support_pure,Set.mem_singleton_iff] at h <;> subst y <;> exact .refl _
  | succ n ih =>
    cases p with
    | done =>
      simp only [run,support_pure,Set.mem_singleton_iff] at h
      subst y
      exact .refl _
    | other k =>
      rw [run,mem_support_bind_iff] at h
      obtain ⟨z,hz,h⟩ := h
      exact (other_step d hz).trans (ih _ _ h)
    | hq x a k =>
      rw [run,mem_support_bind_iff] at h
      obtain ⟨z,hz,h⟩ := h
      exact (read_step d x a hz).1.trans (ih _ _ h)
    | sign a k =>
      cases L with
      | zero =>
        simp only [run,support_pure,Set.mem_singleton_iff] at h
        subst y
        exact .refl _
      | succ L =>
        rw [run,mem_support_bind_iff] at h
        obtain ⟨z,hz,h⟩ := h
        exact (sign_step d a hz).1.trans (ih _ _ h)
#print axioms run_later
end
end Uniform2754.Compiler.Channel.Live
