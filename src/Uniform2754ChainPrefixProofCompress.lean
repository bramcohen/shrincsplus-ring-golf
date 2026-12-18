import Uniform2754ChainPrefixProofBadges
import Uniform2754ChainRepairGapClipSingle
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}



namespace Mixed.Badges


open Packed

def compress (T : Page) : Page :=
  { T with detailed := fun i j w => T.detailed i j (boost w) }

theorem closed (T : Page) (s : ℕ) :
    decode s (compress T).detailed = fun i j w => decode s T.detailed i j (boost w) := rfl

theorem leLow {u a n : ℕ} (w : Window) (i j : Bool) (T : Page) (cut : ℕ)
    (hd : 0 < den u a) (hw : w.k+w.x+w.y+w.z ≤ n) :
    Packed.low u a n w i j (compress T).detailed cut ≤
    Packed.low u a n (boost w) i j (compress T).detailed cut := by
  have sz : (boost w).k+(boost w).x+(boost w).y+(boost w).z ≤ n := hw
  have h := gridLe n u a w
    (stopAt cut (localPrice u a n w i j (decode 1 (compress T).detailed)))
    (by intro x y;unfold stopAt;split;exact le_max_left ..;exact le_rfl) 0 0
  have e : localPrice u a n w i j (decode 1 (compress T).detailed) =
      localPrice u a n (boost w) i j (decode 1 (compress T).detailed) :=
    (same u a n w i j (decode 1 T.detailed)).symm
  rw [Packed.lowEq _ _ _ _ _ _ _ _ _ hd hw,e,Packed.lowEq _ _ _ _ _ _ _ _ _ hd sz] at h
  have hr := (limits a).1
  have pos : 0 < (Packed.scale u a n 1 : ℚ) := by unfold Packed.scale denominator; positivity
  exact_mod_cast (div_le_div_iff_of_pos_right pos).mp h

variable (u n : ℕ) (b : Fin 11) (C : Coarse.Cuts) (T : Page)

def back : ℕ → Page
  | 0 => T
  | t+1 => Packed.step u n C (b.val-(t+1)) (compress (back t))

def book (a : ℕ) := compress (back u n b C T (b.val-a))

def cuts (C : Coarse.Cuts) : Coarse.Cuts := fun a i j w => C a i j (boost w)

theorem backStep (a : ℕ) (ha : a < b.val) :
    book u n b C T a = compress (Packed.step u n C a (book u n b C T (a+1))) := by
  unfold book
  rw [show b.val-a=b.val-(a+1)+1 by omega,back,show b.val-(b.val-(a+1)+1)=a by omega]

theorem checked (hu : Width u) (s : ℕ) (hs : 0<s) :
    checks u n s b (fun a => (book u n b C T a).detailed)
      (fun a => (book u n b C T a).pooled) (cuts C) := by
  have pos (a : ℕ) : 0 < Packed.scale u a n 1 := by
    have hd := Packed.denPos hu a
    have h := (limits a).1
    unfold Packed.scale denominator
    positivity
  refine ⟨?_,?_,hs⟩
  · intro a ha i j w hw
    dsimp only
    rw [backStep u n b C T a ha]
    refine le_trans (Nat.add_le_add_right (leLow w i j
      (back u n b C T (b.val-(a+1))) (cuts C a i j w) (Packed.denPos hu a) hw) _) ?_
    exact Packed.covered _ _ (pos a)
  intro a ha i j k r _
  dsimp only
  rw [backStep u n b C T a ha]
  exact Packed.covered _ _ (pos a)

#print axioms checked
end Mixed.Badges

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
