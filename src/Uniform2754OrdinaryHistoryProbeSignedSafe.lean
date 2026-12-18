import Uniform2754OrdinaryHistoryProbeSignedOrder
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)

def Safe (n : ℕ) := ∀ (L : List (X → ℚ)),L.length ≤ n →
  Ready hit d 0 L → ∀ S,0 ≤ eval hit L S

theorem switchOrdered {n : ℕ} (prev : Safe hit d n) (dark : hit d=∅)
    (q : B) (L K : List (X → ℚ)) (len : L.length + K.length ≤ n+1)
    (g : Ready hit d 0 (L++K)) (S : Finset B) :
    eval hit (L.map (cut hit q) ++ K) S ≤ eval hit (L ++ K) S := by
  induction L using List.reverseRecOn generalizing K with
  | nil => exact le_rfl
  | append_singleton L p ih =>
    simp only [List.length_append,List.length_singleton] at len
    simp only [List.append_assoc,List.singleton_append] at g
    have t := ih (p::K) (by rw [List.length_cons];omega) g
    simp only [List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]
    refine le_trans ?_ t
    rw [perm hit (middle _ _ _),perm hit (middle _ p _),eval,eval]
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_right
    · unfold cut
      split
      · rename_i h
        exact Ready.atMiddle hit d L p K g x
          (by intro e;rw [e,dark] at h;exact notMem_empty _ h)
      exact le_rfl
    exact prev _ (by rw [List.length_append,List.length_map];omega)
      (Ready.before hit d L p K g q) _

theorem safe (dark : hit d=∅) (n : ℕ) : Safe hit d n := by
  induction n with
  | zero =>
    intro L len _ S
    have e : L=[] := by simpa using len
    subst L
    rw [eval]
    split <;> norm_num
  | succ n ih =>
    intro L len g S
    rcases S.eq_empty_or_nonempty with e|⟨q,hq⟩
    · rw [e];exact Ready.total hit d L g
    have h := switchOrdered hit d ih dark q L [] (by simpa using len) (by simpa using g) (S.erase q)
    simp only [List.append_nil] at h
    have e := dropTest hit L (S.erase q) q
    rw [insert_erase hq] at e
    rw [←e] at h
    linarith
#print axioms safe
end Signed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
