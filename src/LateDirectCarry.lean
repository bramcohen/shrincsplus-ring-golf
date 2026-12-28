import LateDirectSlots

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags
open Numeric Numeric.Lookup _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {u b n C D : ℕ} {R : Numeric.Lookup.Rates} {I J Q X Y : Page} {S : SparseBound}

structure Views (n C D : ℕ) (Q X Y : Page) : Prop where
  order : Ordered n Q
  free : Free Q
  full : Covered C (pad n Q) X
  short : Covered D (pad n Q) Y

def again (R : Numeric.Lookup.Rates) (u b n : ℕ) (J X : Page) (S : SparseBound) :=
  pull n b (S.fill (jump R u b n J X))

theorem more {x y : ℕ} (n z : ℕ) (xy : x ≤ y) :
    roundUp n (x+z+12) ≤ roundUp n (y+z+12) := by
  unfold roundUp Packed.upward
  apply Nat.mul_le_mul_left
  apply Nat.div_le_div_right
  omega

theorem increase (h : PageBelow n I J) (A : Deck) (u b : ℕ) (Q : Page) :
    PageBelow n (advance u b n A I Q) (advance u b n A J Q) :=
  ⟨fun i a w hw => more _ _ (h.fine i a w hw),fun i k hk => more _ _ (h.pool i k hk)⟩

theorem expand {x y z : ℕ} (h : Under C x y) (le : y ≤ z) : Under C x z :=
  h.imp (fun a => a.trans le) (fun a => a.trans le)

theorem raise_price (h : PageBelow n I J)
    (cov : Covered C (pad n Q) (pull n b (jump R u b n I X))) :
    Covered C (pad n Q) (pull n b (jump R u b n J X)) := by
  constructor
  · intro i a w
    by_cases hw : w.k+w.x+w.y+w.z ≤ n
    · exact expand (cov.1 i a w) (more _ _ (h.fine i a _ (lifted_ok b a hw).2.1))
    exact Or.inl (by simp [pad,hw])
  intro i k
  by_cases hk : k ≤ n
  · exact expand (cov.2 i k) (more _ _ (h.pool i k hk))
  exact Or.inl (by simp [pad,hk])

theorem lift_twice (n b a : ℕ) (w : Window) :
    lifted n b a (lifted n b a w) = lifted n b a w := by
  have tag (x t : ℕ) : warm x (warm x t) = warm x t := by
    unfold warm
    split <;> omega
  by_cases h : b = 0 ∨ w.k+w.x+w.y+w.z < limit n
  · rw [show lifted n b a w = w by rw [lifted, if_pos h], lifted, if_pos h]
  have e : lifted n b a w =
      {w with z := if a = 2 ∧ b ≤ 7 then n-w.k-w.x-w.y else w.z
              tx := warm w.x w.tx
              ty := warm w.y w.ty
              tz := if a = 3 then warm w.z w.tz else w.tz} := by rw [lifted, if_neg h]
  rw [e,lifted]
  by_cases mid : a = 2 ∧ b ≤ 7
  · have no : a ≠ 3 := by omega
    simp only [if_pos mid,if_neg no,tag,ite_self]
  by_cases late : a = 3
  · simp only [if_neg mid,if_pos late,tag,ite_self]
  simp only [if_neg mid,if_neg late,tag,ite_self]

theorem gather (val : Numeric.Lookup.Valid R) (hu : Width u) (hn : n ≤ 28) (hb : b ≠ 0) (ht : b < 11)
    (views : Views n C D Q X Y) (price : Ordered n I) (fee : Free I)
    (early : b ≤ 7 → ∀ i a w, I.fine i a w = 0) (upper : PageBelow n I J)
    (tests : Passed R u b n D J Y S) :
    Views n C (threshold u b n C) (advance u b n (Direct.deck u b) I Q)
      (pull n b (Numeric.Lookup.marked C S)) (again R u b n J X S) := by
  have p := increase upper (Direct.deck u b) u b Q
  have ok := bounds val hu hn hb views.order views.free views.short tests
  have le : S.Bounds n (advance u b n (Direct.deck u b) I Q) :=
    ⟨fun i a w v x eq => (p.fine i a w x).trans (ok.fine i a w v x eq),
      fun i k v x eq => (p.pool i k x).trans (ok.pool i k v x eq)⟩
  refine ⟨ordered hu ht hn (Direct.agrees u b) views.order price,
    free_step hb fee,marked_slots hu hn ht views.order price early le,?_⟩
  have cov := raise_price upper (recover val hu hn hb ht views.order views.free price early views.full)
  have t := use_lift hu hn ht views.order price early (filled le cov)
  refine ⟨?_,t.2⟩
  intro i a w
  have z := t.1 i a w
  simp only [pull,SparseBound.fill] at z
  simp only [again,pull,SparseBound.fill]
  rw [lift_twice] at z
  exact z

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags
