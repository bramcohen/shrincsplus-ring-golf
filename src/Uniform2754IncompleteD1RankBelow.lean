import Uniform2754IncompleteD1RankMask
import Uniform2754LatePrefixQuote

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide.RankColumn
open _root_.Alias29.Alphabet (word)
set_option Elab.async false

def fastBelow (b z mask : ℕ) :=
  if mask = 0 then wordCount b else
    pop (wordCount b) (keep (wordCount b) (alphabet b) z mask (List.range 4))

theorem filtered (xs : List ℕ) (p : ℕ → Bool) :
    (xs.filter p).length = (xs.map fun y => (p y).toNat).sum := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases e : p y <;> simp [e,ih,Nat.add_comm]

theorem fastBelowEq (b z mask : ℕ) : fastBelow b z mask = below b z mask := by
  rw [fastBelow,below]
  split
  · rfl
  have lo : 0 < wordCount b := by unfold wordCount; split_ifs <;> decide
  have hi : wordCount b < 2^16 := by unfold wordCount; split_ifs <;> decide
  have bit (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide
  rw [keepEq _ _ _ _ _ (fun _ h => List.mem_range.mp h),popEq lo hi _ (fun _ _ => bit _),
    filtered,choices,List.map_map,←List.sum_toFinset _ List.nodup_range]
  have eq : (List.range (wordCount b)).toFinset = range (wordCount b) := by ext; simp
  rw [eq]
  rfl

#print axioms fastBelowEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
