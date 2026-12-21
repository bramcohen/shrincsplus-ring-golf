import Uniform2754IncompleteD1QuietMarks
import Uniform2754IncompleteD1RankInsert

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def copies (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b + 16*copies b n

def extendCode (x n b k : ℕ) := x + 16^n * copies b k

def nextLen (n b k : ℕ) := if b = 0 then n else n+k

theorem copiesEq (b k : ℕ) : copies b k = encodeMasks (quietActive k b) := by
  induction k with
  | zero => simp [copies,quietActive,encodeMasks]
  | succ k ih =>
    rw [copies,ih]
    by_cases h : b = 0
    · simp [h,quietActive,encodeMasks]
    simp [quietActive,h,List.replicate_succ,encodeCons]

theorem encodeJoin (l m : List ℕ) :
    encodeMasks (l ++ m) = encodeMasks l + 16^l.length * encodeMasks m := by
  induction l with
  | nil => simp [encodeMasks]
  | cons a l ih =>
    rw [List.cons_append,encodeCons,ih,encodeCons,List.length_cons,pow_succ',
      Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc]

structure QuietCode (xs : List ℕ) (x n : ℕ) : Prop where
  witness : ∃ ys, xs.Perm ys ∧ encodeMasks ys = x ∧ ys.length = n ∧
    ∀ a ∈ ys, a ≠ 0 ∧ a < 16

theorem quietEmpty : QuietCode [] 0 0 := ⟨[],List.Perm.refl _,rfl,rfl,by simp⟩

theorem QuietCode.extend {xs : List ℕ} {x n b : ℕ} (h : QuietCode xs x n)
    (hb : b < 16) (k : ℕ) :
    QuietCode (quietActive k b ++ xs) (extendCode x n b k) (nextLen n b k) := by
  obtain ⟨ys,perm,rfl,rfl,good⟩ := h.witness
  refine ⟨ys ++ quietActive k b, List.perm_append_comm.trans (perm.append_right _),?_,?_,?_⟩
  · rw [encodeJoin,extendCode,copiesEq]
  · simp only [List.length_append,nextLen,quietActive]
    split <;> simp
  intro a ha
  rcases List.mem_append.mp ha with left | right
  · exact good _ left
  unfold quietActive at right
  split at right
  · contradiction
  rw [(List.mem_replicate.mp right).2]
  exact ⟨by assumption,hb⟩

theorem QuietCode.decode {xs : List ℕ} {x n : ℕ} (h : QuietCode xs x n) (hn : n ≤ 7) :
    xs.Perm (decodeMasks 7 x) := by
  obtain ⟨ys,perm,rfl,rfl,good⟩ := h.witness
  rw [decodeEncode hn good]
  exact perm

#print axioms QuietCode.extend
#print axioms QuietCode.decode
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
