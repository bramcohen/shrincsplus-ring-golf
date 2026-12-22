import Uniform2754IncompleteD1ChildMatch
import Uniform2754IncompleteD1FeeUpdate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {u : Frame n j}

def spent (F : Fin n → ℕ) : Choice n → ℚ
  | .idle => 1
  | .single l _ _ => F l
  | .pair l o => (F l : ℚ) * F o

theorem spentPos (F : Fin n → ℕ) (pos : ∀ i, 1 ≤ F i) (c : Choice n) :
    0 < spent F c := by
  have h (i) : (0:ℚ) < F i := by exact_mod_cast pos i
  cases c with
  | idle => exact zero_lt_one
  | single l _ _ => exact h l
  | pair l o => exact mul_pos (h l) (h o)

def released (r : Row) (t : ℕ) (s : State) : Choice n → ℚ
  | .single _ visit far => releasePrice (rebate r t s && !s.pending) visit far
  | _ => 1

theorem releasedNN (r : Row) (t : ℕ) (s : State) (c : Choice n) :
    0 ≤ released r t s c := by
  cases c with
  | idle | pair => exact zero_le_one
  | single => simp only [released,releasePrice]; split <;> norm_num

def pinRate (k : Fin 3) (t : ℕ) (d : Fin n → ℕ) : Choice n → ℚ
  | .idle => 1
  | .single l _ far => rate k t (if far then .alternate else .center) (d l == 0) / 2
  | .pair l o => rate k (t+1) .alternate (d l == 0) * rate k (t+1) .outer (d o == 0)

def affected : Choice n → Finset (Fin n)
  | .idle => ∅
  | .single l _ _ => {l}
  | .pair l o => {l,o}

theorem pinBound (P : Ticket → Prop) (H : Conditions n) (x : Ticket)
    (c : Choice n) (d F : Fin n → ℕ)
    (live : ∀ i ∈ affected c, Dormant k x j (H i) (d i) (F i) ∧ d i ≤ t)
    (lt : c ≠ .idle → t < j) (hi : j < 44)
    (diff : ∀ l o, c = .pair l o → l ≠ o) :
    weight P (pins k t x H c) ≤ weight P H * (spent F c * pinRate k t d c) := by
  cases c with
  | idle => simp [pins,spent,pinRate]
  | single l visit far =>
    obtain ⟨h,time⟩ := live l (by simp [affected])
    have bound := directWeight P h time (lt (by simp)).le ((lt (by simp)).trans hi).le visit far
    simp only [pins,spent,pinRate]
    refine bound.trans (le_of_eq ?_)
    ring
  | pair l o =>
    obtain ⟨h,time⟩ := live l (by simp [affected])
    obtain ⟨g,age⟩ := live o (by simp [affected])
    have bound := doubleWeight P (diff l o rfl) h g time age (lt (by simp)) ((lt (by simp)).trans hi)
    simp only [pins,spent,pinRate]
    refine bound.trans (le_of_eq ?_)
    ring

#print axioms pinBound
#print axioms spentPos
#print axioms releasedNN
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
