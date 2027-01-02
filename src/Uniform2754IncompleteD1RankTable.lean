import Uniform2754IncompleteD1RankMask
import Uniform2754LatePrefixQuote
import Uniform2754IncompleteD1RankTree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
noncomputable section
open Finset
open scoped Classical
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

end LoadFamily
end Prefix
end
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide.RankColumn
open _root_.Alias29.Alphabet (word)
set_option Elab.async false

def entry (b i : ℕ) :=
  fastBelow b (word (alphabet b) (i/16)) (i%16)

def lookup (x i m : ℕ) := _root_.Uniform2754.SideEval.Wide.digit 12 (i*16+m) x

def tableCheck (b x : ℕ) := audit (entry b) 12 15 0 (wordCount b * 16) x

theorem auditJoin {f : ℕ → ℕ} {w d start n x : ℕ} (h : 1 < n)
    (lo : audit f w d start (n/2) (x%2^(n/2*w)) = true)
    (hi : audit f w d (start+n/2) (n-n/2) (x/2^(n/2*w)) = true) :
    audit f w (d+1) start n x = true := by
  rw [audit, if_neg (Nat.not_le_of_lt h)]
  rw [Bool.and_eq_true]
  exact ⟨lo,hi⟩

theorem lookupEq {b x : ℕ} (ok : tableCheck b x = true)
    (i m : ℕ) (hi : i < wordCount b) (hm : m < 16) :
    lookup x i m = below b (word (alphabet b) i) m := by
  have depth : wordCount b * 16 ≤ 2^15 := by unfold wordCount; split_ifs <;> decide
  have h := auditEq depth (show audit (entry b) 12 15 0 (wordCount b * 16) x = true from ok)
    (i*16+m) (by omega)
  rw [Nat.zero_add,entry,show (i*16+m)/16 = i by omega,
    show (i*16+m)%16 = m by omega,fastBelowEq] at h
  exact h.symm

end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
