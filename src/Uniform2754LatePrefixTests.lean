import Mathlib.Tactic.Positivity
import Uniform2754LatePrefixOld
import Uniform2754LatePrefixRegister

/-! The local cases for a trace. The pending inner lane can join on
any of the cases, after the rank decision has already been made. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
variable {n : ℕ}

inductive RankAction (μ : Fin n → ℕ) (K : Finset (Fin n)) (k : ℕ) :
    Check → Finset (Fin n) → Finset (Fin n) → Prop where
  | skip : RankAction μ K k .skip ∅ K
  | old (size : k = K.card) :
      RankAction μ K k .old (if k > 3 then ∅ else K) K
  | join (i : Fin n) (clear : μ i = 0) (off : i ∉ K) :
      RankAction μ K k .join {i} (insert i K)
  | leave (i : Fin n) (clear : μ i = 0) (off : i ∉ K) :
      RankAction μ K k .leave {i} K
  | grow {d H L} (act : RankAction μ K k d H L)
      (i : Fin n) (clear : μ i = 0) (off : i ∉ H) : RankAction μ K k d H (insert i L)

variable {μ : Fin n → ℕ} {K H L : Finset (Fin n)} {k : ℕ} {d : Check} {m : Marks}

theorem RankAction.record (h : RankAction μ K k d H L) (t : ℕ) (r : Registry K μ m) :
    Registry L (groupMask H μ (t%4)) (m.update k (2^(t%4)) d) := by
  have zero : groupMask ∅ μ (t%4) = μ := by funext i; simp [groupMask]
  have one (i : Fin n) (clear : μ i = 0) :
      groupMask {i} μ (t%4) = Function.update μ i (2^(t%4)) := by
    funext j
    by_cases e : j = i
    · simp [e,groupMask,clear]
    · simp [e,groupMask]
  have nz : (2:ℕ)^(t%4) ≠ 0 := Nat.ne_of_gt (by positivity)
  induction h with
  | skip => rw [zero]; exact r
  | old size =>
    by_cases big : k > 3
    · rw [if_pos big,zero,Marks.update,if_pos big]; exact r
    · rw [if_neg big,size]
      exact r.old (by omega) (t%4)
  | join i clear off =>
    rw [one i clear]
    exact (r.send off clear nz k).1
  | leave i clear off =>
    rw [one i clear]
    exact (r.send off clear nz k).2
  | grow act i clear off ih => exact ih.grow (by simp [groupMask,off,clear])

#print axioms RankAction.record
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
