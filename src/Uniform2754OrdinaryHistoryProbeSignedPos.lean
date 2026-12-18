import Uniform2754OrdinaryHistoryProbeSignedCore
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

theorem middle (L : List (X → ℚ)) (p : X → ℚ) (K : List (X → ℚ)) :
    List.Perm (L ++ p::K) (p::(L++K)) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons a L ih => exact (List.Perm.cons a ih).trans (List.Perm.swap _ _ _)

def Pos (n : ℕ) := ∀ (L : List (X → ℚ)),L.length ≤ n →
  (∀ p ∈ L,Good hit d n p) → ∀ S,0 ≤ eval hit L S

theorem switchCut {n : ℕ} (prev : Pos hit d n) (dark : hit d=∅)
    (q : B) (L K : List (X → ℚ)) (len : L.length + K.length ≤ n+1)
    (a : ∀ p ∈ L,Good hit d (n+1) p) (b : ∀ p ∈ K,Good hit d n p) (S : Finset B) :
    eval hit (L.map (cut hit q) ++ K) S ≤ eval hit (L ++ K) S := by
  induction L generalizing K with
  | nil => exact le_rfl
  | cons p L ih =>
    have G := a p (by simp)
    have H : ∀ r ∈ L,Good hit d (n+1) r := fun r hr => a r (by simp [hr])
    have v : ∀ r ∈ cut hit q p :: K,Good hit d n r := by
      intro r hr
      rcases List.mem_cons.mp hr with h|h
      · subst r;exact G.restrict hit d q
      exact b r h
    simp only [List.length_cons] at len
    have c := ih (cut hit q p::K) (by simp;omega) H v
    rw [perm hit (middle _ _ _),perm hit (middle L _ _)] at c
    rw [List.map_cons,List.cons_append,List.cons_append]
    refine c.trans ?_
    rw [eval,eval]
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_right
    · unfold cut
      split
      · rename_i h
        exact G.1 x (by intro e;rw [e,dark] at h;exact notMem_empty _ h)
      exact le_rfl
    apply prev (L++K) (by rw [List.length_append];omega)
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact (H r h).weaken hit d (by omega)
    exact b r h

theorem emptyRate (L : List (X → ℚ)) :
    eval hit L ∅ = (L.map fun p => ∑ x,p x).prod := by
  induction L with
  | nil => simp [eval]
  | cons p L ih => simp [eval,ih,sum_mul]

theorem positive (dark : hit d=∅) (n : ℕ) : Pos hit d n := by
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
    · rw [e,emptyRate]
      apply List.prod_nonneg
      intro y hy
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
      simpa using (g p hp).2 ∅ (by simp)
    have h := switchCut hit d ih dark q L [] (by simpa using len) g (by simp) (S.erase q)
    simp only [List.append_nil] at h
    have e := dropTest hit L (S.erase q) q
    rw [insert_erase hq] at e
    rw [←e] at h
    linarith

#print axioms positive
end Signed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
