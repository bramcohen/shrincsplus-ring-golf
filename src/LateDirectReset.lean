import LateDirectGrouped
import LateDirectTagStep

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags
open Numeric
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

variable {u b n : ℕ} {Q I : Page} {A : Deck}

def pad (n : ℕ) (Q : Page) : Page where
  fine i a w := if w.k+w.x+w.y+w.z ≤ n then Q.fine i a w else 0
  pool i k := if k ≤ n then Q.pool i k else 0

theorem pad_le (n : ℕ) (Q : Page) : PageBelow n Q (pad n Q) :=
  ⟨fun _ _ _ h => le_of_eq (by simp [pad,h]), fun _ _ h => le_of_eq (by simp [pad,h])⟩

def Free (Q : Page) :=
  ∀ (i : Bool) (j r t : ℕ), 6 ≤ j →
    Q.fine i 1 ⟨j,0,0,r,t,0,0⟩ = Q.fine i 1 ⟨j,0,0,r,0,0,0⟩

theorem free_step (hb : b ≠ 0) (h : Free I) : Free (advance u b n A I Q) := by
  intro i j r t hj
  let w : ℕ → Window := fun x => ⟨j,0,0,r,x,0,0⟩
  have eq (p : ℕ) (hp : j ≤ p) : next n b Q 1 (w t) p = next n b Q 1 (w 0) p := by
    funext o a s
    have d (x : ℕ) : depth b 1 (w x) p = 1 := by rw [depth,if_neg (by omega)]
    simp only [next,d,shift,if_true]
    rfl
  have lower : low u b n A Q i 1 (w t) = low u b n A Q i 1 (w 0) := by
    unfold low
    change compact u b n j (rates u b n 1 (w 0)) (cut b n j)
      (fun e l => applyPacked A 0 28 j (e+l) i (next n b Q 1 (w t) (j+(e+l))) e) =
      compact u b n j (rates u b n 1 (w 0)) (cut b n j)
      (fun e l => applyPacked A 0 28 j (e+l) i (next n b Q 1 (w 0) (j+(e+l))) e)
    congr 1
    funext e l
    rw [eq _ (by omega)]
  change (advance u b n A I Q).fine i 1 (w t) = (advance u b n A I Q).fine i 1 (w 0)
  simp only [advance,lower]
  rw [show I.fine i 1 (w t) = I.fine i 1 (w 0) from h i j r t hj]

theorem reset_ok (q : Ordered n Q) (h : Free Q) : Lookup.ResetBound n (pad n Q) := by
  intro a w j hj _ o t s hs
  let r := Middle.count n a w j
  simp only [Middle.reset, pad]
  split
  · next valid =>
    by_cases e : s < j
    · rw [if_pos e]
      refine q _ _ _ _ ?_ rfl valid
      exact ⟨rfl,rfl,rfl,Or.inl rfl,by dsimp only; unfold Badges.raise; split <;> omega, le_rfl,le_rfl⟩
    have u : s = j := by omega
    subst s
    simp only [Nat.sub_self,lt_self_iff_false,if_false]
    exact le_of_eq (h _ _ _ _ (by omega))
  exact le_rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags
