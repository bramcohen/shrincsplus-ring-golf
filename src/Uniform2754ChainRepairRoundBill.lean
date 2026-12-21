import Uniform2754ChainRepairRoundTensor

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded
open Banks _root_.Alias29

noncomputable section

def reserveN (s a : Nat) (X : Nat → Nat) (h : Nat) :=
  addN (fun i => Nat.mul (Nat.mul (ch a i) (bindN (Nat.add i h) X))
    (radixFee s ^ (Nat.sub a i))) (Nat.add a 1)

def bundleN (s a h : Nat) (F : Sheet) (X : Nat → Nat) :=
  addN (fun j => addN (fun l =>
    Nat.mul (Nat.mul (falling h j)
      (bindN (Nat.add l (Nat.sub h j)) (reserveN s a X))) (F j l)) (Nat.add j 1)) 9

def pooled (n s : Nat) (T : Tensor) (X : Sheet) (a h : Nat) :=
  let A := high n a
  ceilQ (bundleN s A h (T (low a) 0) (fun j => topN (fun i => X i j) (Nat.add A 1)))
    (denom s A)

def entries (s a h : Nat) (T : Tensor) (X : Sheet) : Page := fun i m =>
  Nat.mul (bundleN s (Nat.sub a i) h (T a m) (X i)) (radixFee s ^ i)

def covered (k : Nat) (P : Page) (i m : Nat) :=
  topN (fun t => if subMask t m && (k==0 || t != 15) then P i t else 0) 16

def Banks.precise (A : Banks) (j : Fin 11) (T : Tensor) (X : Sheet) (a k d h : Nat) :=
  let s := 4*j.val
  let x := mode j 5 a
  let W := A.stored x k d
  let P := entries s a h T X
  ceilQ (addN (fun i => addN (fun m =>
    Nat.mul (Nat.mod (Nat.shiftRight (W m) (Nat.mul 144 i)) (2^144))
      (if a<5 then P i m else covered (if k=0 then 0 else 1) P i m)) 16) (Nat.add a 1))
      (divisor x k d * denom s a)

def Banks.replay (A : Banks) (n : Nat) (j : Fin 11) (T : Tensor) (X : Sheet) (k h : Nat) :=
  addN (fun d => Nat.mul (ch h d) (bindN (Nat.add k d) fun a =>
    bindN (Nat.sub h d) fun r =>
      if a<9 then A.precise j T X a k d r else
        Nat.mul (6^d) (bindN (low a) fun u => pooled n (4*j.val) T X u r))) (Nat.add h 1)

end

theorem reserveEq (s a : Nat) (X : Nat → Nat) (h : Nat) :
    reserveN s a X h = reuse s a X h := by
  unfold reserveN reuse
  simp only [addNEq, chEq, bindNEq]
  rfl

theorem bundleLe {F G : Sheet} (s a h : Nat) (X : Nat → Nat)
    (p : ∀ j, j<9 → ∀ l, l≤j → F j l ≤ G j l) :
    bundle s a h F X ≤ bundleN s a h G X := by
  unfold bundle minor bundleN
  rw [addNEq]
  apply accLe
  intro j hj
  rw [addNEq]
  apply accLe
  intro l hl
  rw [bindNEq, reserveEq]
  exact Nat.mul_le_mul_left _ (p j hj l (Nat.le_of_lt_succ hl))

variable {n s : Nat} {g : Goals} {T : Tensor}

theorem pooledLe (p : Cover s g T 0 (n+1)) (X : Sheet) (a h : Nat)
    (e : 9 ≤ a) (u : a ≤ n) :
    ceilQ (large n s g X a h) (denom s (high n a)) ≤ pooled n s T X (low a) h := by
  have h₁ : high n (low a) = high n a := by
    by_cases ha : a<16 <;> simp [low, high, ha]
  have h₂ : low (low a) = low a := by
    by_cases ha : a<16 <;> simp [low, ha]
  unfold pooled large
  simp only [h₁, h₂, topNEq]
  apply ceilLe
  exact bundleLe _ _ _ (maxStore (high n a) X) (fun _ hj _ hl => p.bulk e u hj hl)

theorem entryLe (p : Cover s g T 0 (n+1)) (X : Sheet) (a h i m : Nat)
    (e : a<9) (u : a≤n) (hm : m<16) :
    individual s g (a+h) a X i m ≤ entries s a h T X i m := by
  unfold individual entries
  rw [Nat.add_sub_cancel_left]
  apply Nat.mul_le_mul_right
  apply bundleLe
  intro j hj l hl
  have z := p a (Nat.zero_le _) (by omega) m hm j hj l hl
  simpa only [row, low, if_pos e, if_pos (show a<16 by omega)] using z

theorem coveredLe (k : Nat) (P Q : Page) (i m : Nat)
    (z : ∀ t, t<16 → P i t ≤ Q i t) :
    envelope k P i m ≤ covered (if k=0 then 0 else 1) Q i m := by
  rw [covered, topNEq]
  apply maxLe
  intro t ht
  refine Nat.le_trans ?_ (termLe ht)
  by_cases e : k=0
  · subst k
    simp only [beq_self_eq_true, Bool.true_or, Bool.and_true, ↓reduceIte]
    split
    · exact z t ht
    · exact Nat.le_refl _
  · have h : (k==0) = false := by simp [e]
    rw [if_neg e, h]
    change (if subMask t m && (false || t != 15) then P i t else 0) ≤
      if subMask t m && (false || t != 15) then Q i t else 0
    split
    · exact z t ht
    · exact Nat.le_refl _

theorem preciseLe (A : Banks) (j : Fin 11) (p : Cover (4*j.val) g T 0 (n+1))
    (X : Sheet) (k d r : Nat) (e : k+d<9) (u : k+d ≤ n) :
    A.small j g X (k+d+r) k d ≤ A.precise j T X (k+d) k d r := by
  unfold small totalPrice Banks.take mulPage precise
  dsimp only
  rw [addNEq]
  apply ceilLe
  apply accLe
  intro i _
  rw [addNEq]
  apply accLe
  intro m hm
  rw [cellEq]
  apply Nat.mul_le_mul_left
  unfold mode
  split
  · exact entryLe p X _ _ i m e u hm
  · exact coveredLe _ _ _ _ _ (fun t ht => entryLe p X _ _ i t e u ht)

theorem replayLe (A : Banks) (j : Fin 11) (p : Cover (4*j.val) g T 0 (n+1))
    (X : Sheet) (k h : Nat) (u : k+h ≤ n) :
    total (A.tab n j g X) k h ≤ A.replay n j T X k h := by
  unfold total replay
  rw [addNEq]
  apply accLe
  intro d hd
  rw [chEq, bindNEq, bindNEq]
  apply Nat.mul_le_mul_left
  change A.tab n j g X (k+h) k d ≤ if k+d<9 then A.precise j T X (k+d) k d (h-d)
    else 6^d * bindN (low (k+d)) (fun a => pooled n (4*j.val) T X a (h-d))
  rw [tab, bindNEq]
  split
  · rw [show k+h=k+d+(h-d) by omega]
    exact preciseLe A j p X _ _ _ (by omega) (by omega)
  · rw [show k+h-(k+d)=h-d by omega]
    exact Nat.mul_le_mul_left _ (pooledLe p X _ _ (by omega) (by omega))

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded
