import Uniform2754IncompleteD1RankNormalize

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LastRank
open LoadFamily

abbrev Rows := List (ℕ × ℕ)

def addWord (w : ℕ) : Rows → Rows
  | [] => [(w,1)]
  | (v,m) :: tail => if w = v then (v,m+1) :: tail else (w,1) :: (v,m) :: tail

def packWords (ws : List ℕ) := ws.foldr addWord []

def weightedSum (f : ℕ → ℕ) (rs : Rows) :=
  (rs.map fun r => r.2 * f r.1).sum

theorem addWord_eq (f : ℕ → ℕ) (w : ℕ) (rs : Rows) :
    weightedSum f (addWord w rs) = f w + weightedSum f rs := by
  cases rs with
  | nil => simp [weightedSum,addWord]
  | cons x xs =>
    obtain ⟨v,m⟩ := x
    by_cases h : w = v <;> simp [weightedSum,addWord,h,add_mul] <;> ring

theorem packWords_eq (f : ℕ → ℕ) (ws : List ℕ) :
    weightedSum f (packWords ws) = (ws.map f).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change weightedSum f (addWord w (packWords ws)) = _
    rw [addWord_eq,ih,List.map_cons,List.sum_cons]

#print axioms addWord_eq
#print axioms packWords_eq
end LastRank
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
