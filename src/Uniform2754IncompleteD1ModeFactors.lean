import Uniform2754IncompleteD1ActivationFactors

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily
open _root_.Uniform2754.D1.Fresh

variable {r : Row} {s : State} {c t : ℕ} {F : ℕ → State → ℚ}

theorem modeFactor (h : represents r c F) (flat : uniformAt r t s)
    (price : Price) (split : Marks) (a mode : ℕ) :
    Factors r.width c s.count (fun q =>
      modeCost price (atLoad r q) t (F q) s split a mode) := by
  let m := {split with retired := split.retired ++ s.marks.retired}
  let i := a + m.active.length
  by_cases last : t = r.last → i = s.center
  · have ex (q : ℕ) := actionSum price (atLoad r q) t (F q) s m i mode split a rfl rfl last
    simp only [ex]
    refine Factors.add ?_ (newFactor h flat price m i mode)
    have same (q : ℕ) : idleAllowed (atLoad r q) t s mode = idleAllowed r t s mode := rfl
    simp only [same]
    by_cases allowed : idleAllowed r t s mode = true
    · simp only [if_pos allowed]
      exact actionFactor h price t s m (idleAction r t s i mode)
    simp only [if_neg allowed]
    exact Factors.zero
  apply Factors.zero.congr
  intro q _
  have eq : (t == (atLoad r q).last && i != s.center) = true := by
    simp only [atLoad,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    exact ⟨by by_contra h; exact last (fun e => (h e).elim),fun e => last (fun _ => e)⟩
  unfold modeCost
  exact (if_pos eq).symm

theorem thinFactor (h : represents r c F) (flat : uniformAt r t s)
    (price : Price) (split : Marks) (a : ℕ) :
    Factors r.width c s.count (fun q =>
      afterThin price (atLoad r q) t (F q) s split a) := by
  have rem : Factors r.width c s.count (fun q =>
      remaining price (atLoad r q) t (F q) s split a) := by
    simp only [←modeDecomposition]
    apply Factors.list (List.range (if s.pending then 3 else 1))
      (fun mode q => (modeWeight s.pending (rebate r t s) mode : ℚ) / 4 *
        modeCost price (atLoad r q) t (F q) s split a mode)
    intro mode _
    exact (modeFactor h flat price split a mode).scale (by positivity)
  apply (rem.scale (show 0 ≤ (2^s.center : ℚ)⁻¹ by positivity)).congr
  intro q _
  rw [remaining,inv_mul_cancel_left₀ (by positivity)]

#print axioms thinFactor
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
