import Uniform2754IncompletePathSpan
import Uniform2754IncompletePathLocal
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

namespace Discount
variable {q : ℕ} (p : Tapes (Fin q))

theorem laterSpan {u t n : ℕ} (f : FrameOf)
    (old : ∀ j, t < j → j ≤ 45 → (known p j).card ≤ reach u j)
    (leaf : q ≤ reach u 46) (early : t < 46-n) (h : ℕ) (l : ℤ) (w : ℕ) :
    (localKnown p f (46-n) h l w).card ≤ window q u n w := by
  induction n generalizing h l w with
  | zero =>
    rw [window]
    exact le_min (atMost ..) ((card_le_card (filter_subset _ _)).trans
      ((finalSize p).trans ((Fintype.card_fin q).le.trans leaf)))
  | succ n ih =>
    have a := old (46-(n+1)) early (by omega)
    rw [reach,show 46-(46-(n+1))=n+1 by omega] at a
    rw [window]
    refine le_min (atMost ..) (le_min ((card_le_card (filter_subset _ _)).trans a) ?_)
    split
    · have e := localStep p f (46-(n+1)) h l w (by omega) (by omega)
      rw [show 46-(n+1)+1=46-n by omega,show (2:ℤ)*w=((2*w:ℕ):ℤ) by simp] at e
      have b := ih (by omega) (h+1) (2*l) (2*w)
      rw [Fintype.card_fin] at e
      omega
    exact atMost ..

def caps (q u t h j : ℕ) := window q u (46-(t+h)) (2^j)

theorem limit {u t n r h m : ℕ} (pos : 0 < q) (t0 : 1 ≤ t)
    (hp : 0 < h) (time : t+h ≤ 45) (short : h ≤ 11) (mode : m=0 ∨ h=11)
    (low : m ≤ width n q r h) (leaf : q ≤ reach u 46)
    (old : ∀ j, t < j → j ≤ 45 → (known p j).card ≤ reach u j)
    (cur : (known p t).card ≤ n) (run : (exits (available p (t-1))).card ≤ r) :
    (known p t).card*2^h ≤ bill q h (reach u (t+h)) m (width n q r) (caps q u t h) := by
  have sub := ordinary p (t-1)
  have card := cardinal p (Fintype.card_fin q).le (t-1)
  rw [Nat.sub_add_cancel t0] at sub card
  refine price p t h _ m _ _ pos (by omega) mode low ?_ ?_ (old _ (by omega) time)
  · intro j hj z
    exact (paid sub card j (hj.trans short) z).trans (widthLarge cur run j)
  intro j hj z
  have a := laterSpan p (n:=46-(t+h)) ⟨z,false⟩ old leaf (by omega) j 0 (2^j)
  rw [show 46-(46-(t+h))=t+h by omega] at a
  simp only [Nat.cast_pow,Nat.cast_ofNat] at a
  exact (localCount p (t+h) j z (by omega)).trans a

#print axioms limit
end Discount
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
