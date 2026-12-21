import Uniform2754IncompleteD1RankInsert

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def projectKey (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x =>
    if Nat.beq x 0 then 0 else
    let m := (x%16) &&& d
    let rest := projectKey d n (x/16)
    if Nat.beq m 0 then rest else insertMask m n rest

def projected (d n x : ℕ) :=
  ((decodeMasks n x).map fun m => m &&& d).filter (· != 0)

theorem decodeLength (n x : ℕ) : (decodeMasks n x).length ≤ n := by
  induction n generalizing x with
  | zero => simp [decodeMasks]
  | succ n ih =>
    rw [decodeMasks]
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

theorem projectedLength (d n x : ℕ) : (projected d n x).length ≤ n := by
  apply List.length_filter_le _ _ |>.trans
  rw [List.length_map]
  exact decodeLength _ _

theorem decodeSmall (n x a : ℕ) (ha : a ∈ decodeMasks n x) : a < 16 := by
  induction n generalizing x with
  | zero => simp [decodeMasks] at ha
  | succ n ih =>
    rw [decodeMasks] at ha
    split at ha
    · contradiction
    rcases List.mem_cons.mp ha with rfl | ht
    · exact Nat.mod_lt _ (by decide)
    exact ih _ ht

theorem projectedGood (d n x : ℕ) (m : ℕ) (h : m ∈ projected d n x) :
    m ≠ 0 ∧ m < 16 := by
  obtain ⟨h,ne⟩ := List.mem_filter.mp h
  refine ⟨by simpa using ne,?_⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  exact lt_of_le_of_lt Nat.and_le_left (decodeSmall n x a ha)

theorem projectKeyEq (d n x : ℕ) :
    ∃ ms, List.Perm ms (projected d n x) ∧ projectKey d n x = encodeMasks ms := by
  induction n generalizing x with
  | zero => exact ⟨[],List.Perm.refl _,rfl⟩
  | succ n ih =>
    by_cases zero : x = 0
    · subst x
      exact ⟨[],List.Perm.refl _,rfl⟩
    obtain ⟨ms,p,e⟩ := ih (x/16)
    have l : ms.length ≤ n := p.length_eq.trans_le (projectedLength _ _ _)
    have g (a) (ha : a ∈ ms) := (projectedGood _ _ _ a (p.mem_iff.mp ha)).2
    rw [projectKey,if_neg (by simpa [Nat.beq_eq] using zero)]
    unfold projected
    rw [decodeMasks,if_neg zero,List.map_cons,List.filter_cons]
    dsimp only
    by_cases h : (x%16 &&& d) = 0
    · refine ⟨ms,?_,?_⟩
      · simpa [h,projected] using p
      · simpa [h,Nat.beq_eq] using e
    obtain ⟨ys,q,r⟩ := insertMaskEq (x%16 &&& d) l g
    refine ⟨ys,?_,?_⟩
    · simpa [h,projected] using q.trans (p.cons _)
    · simpa [Nat.beq_eq,h,e] using r

#print axioms projectKeyEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
