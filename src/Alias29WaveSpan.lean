import Alias29WaveLocal
import Alias29WaveStats
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
def window (q z : ℕ) : ℕ → ℕ → ℕ
  | 0,w => min w (bound z 0)
  | n+1,w => min w (min (bound z (n+1))
      (if w ≤ 1024 then (q+window q z n (2*w))/2 else w))
variable {H : Type} [Fintype H] (p : Tapes H) (f : FrameOf) {q z : ℕ}
theorem atMost (t h : ℕ) (l : ℤ) (w : ℕ) :
    (localKnown p f t h l w).card ≤ w := by
  classical
  let D := Ico l (l+w)
  have e : D.card=w := by simp [D]
  refine le_trans (b:=D.card) ?_ e.le
  let S := localKnown p f t h l w
  have get (y : Site) (hy : y ∈ S) : ∃ v ∈ D, f.atSite h y v := by
    obtain ⟨v,a,b,c⟩ := (mem_filter.mp hy).2
    exact ⟨_,mem_Ico.mpr ⟨a,b⟩,c⟩
  choose! v g k using get
  apply card_le_card_of_injOn v g
  intro a ha b hb u
  have r := k a ha
  rw [u] at r
  exact FrameOf.siteUnique r (k b hb)
theorem span (hq : Fintype.card H ≤ q) (v : valid q z) (n : ℕ) (hn : n ≤ 45)
    (h : ℕ) (l : ℤ) (w : ℕ) :
    (localKnown p f (46-n) h l w).card ≤ window q z n w := by
  induction n generalizing h l w with
  | zero =>
    rw [window]
    exact le_min (atMost ..) ((card_le_card (filter_subset _ _)).trans (globalCap p hq v 0 hn))
  | succ n ih =>
    rw [window]
    refine le_min (atMost ..) (le_min ((card_le_card (filter_subset _ _)).trans (globalCap p hq v _ hn)) ?_)
    split
    · rename_i small
      have e := localStep p f (46-(n+1)) h l w (by omega) (by omega)
      rw [show 46-(n+1)+1=46-n by omega,show (2:ℤ)*w=((2*w:ℕ):ℤ) by simp] at e
      have b := ih (by omega) (h+1) (2*l) (2*w)
      omega
    exact atMost ..
#print axioms span
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave
