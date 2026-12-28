import LateDirectLift

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags
open Numeric Numeric.Lookup _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {u n b C : ℕ} {Q Y I : Page} {R : Numeric.Lookup.Rates} {S : SparseBound}

theorem selected {p : Prop} [Decidable p] {v : ℕ} {x : Option ℕ}
    (h : (if p then x else none) = some v) : p ∧ x = some v := by
  by_cases hp : p
  · exact ⟨hp,by simpa only [if_pos hp] using h⟩
  rw [if_neg hp] at h
  contradiction

def test (R : Numeric.Lookup.Rates) (u b n C : ℕ) (I Y : Page) (i : Bool) (a : ℕ) (w : Window) (v : ℕ) :=
  decide (b = 10 ∨ Numeric.Lookup.raw R u b n Y i a w < C) &&
    decide ((jump R u b n I Y).fine i a w ≤ v)

structure Passed (R : Numeric.Lookup.Rates) (u b n C : ℕ) (I Y : Page) (S : SparseBound) : Prop where
  fine : ∀ i a w v, S.fine i a w = some v → Tags.test R u b n C I Y i a w v = true
  pool : ∀ i k v, S.pool i k = some v → poolTest R u b n C I Y i k v = true

theorem bounds (val : Numeric.Lookup.Valid R) (hu : Width u) (hn : n ≤ 28) (hb : b ≠ 0)
    (q : Ordered n Q) (f : Free Q) (cov : Covered C (pad n Q) Y)
    (t : Passed R u b n C I Y S) :
    S.Bounds n (advance u b n (Direct.deck u b) I Q) := by
  have l := advance_mono_page hu hn (Direct.agrees u b) I (pad_le n Q)
  have r := jump_ok val hu hn hb (reset_ok q f) I
  constructor
  · intro i a w v hw eq
    have ok := t.fine i a w v eq
    simp only [Tags.test,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine (l.fine i a w hw).trans ((r.fine i a w hw).trans (le_trans ?_ ok.2))
    rcases ok.1 with ten|small
    · simp only [jump,if_pos ten,le_refl]
    exact charge_le _ _ ((raw_under cov R hb i a w).finish small)
  intro i k v hk eq
  have ok := t.pool i k v eq
  simp only [poolTest,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine (l.pool i k hk).trans ((r.pool i k hk).trans (le_trans ?_ ok.2))
  rcases ok.1.2 with ten|small
  · simp only [jump,Numeric.Lookup.step,if_pos ten,le_refl]
  exact charge_le _ _ ((pool_under cov R.pool u b n i k 0 (Or.inl hb)).finish small)

theorem filled (ok : S.Bounds n Q) (cov : Covered C (pad n Q) Y) :
    Covered C (pad n Q) (S.fill Y) := by
  constructor
  · intro i a w
    cases e : S.fine i a w with
    | none => simpa [SparseBound.fill,e] using cov.1 i a w
    | some v =>
      apply Or.inl
      simp only [pad,SparseBound.fill,e,Option.getD]
      split
      · next h => exact ok.fine i a w v h e
      exact Nat.zero_le _
  intro i k
  cases e : S.pool i k with
  | none => simpa [SparseBound.fill,e] using cov.2 i k
  | some v =>
    apply Or.inl
    simp only [pad,SparseBound.fill,e,Option.getD]
    split
    · next h => exact ok.pool i k v h e
    exact Nat.zero_le _

theorem use_lift (hu : Width u) (hn : n ≤ 28) (ht : b < 11)
    (q : Ordered n Q) (price : Ordered n I)
    (early : b ≤ 7 → ∀ i a w, I.fine i a w = 0)
    (h : Covered C (pad n (advance u b n (Direct.deck u b) I Q)) Y) :
    Covered C (pad n (advance u b n (Direct.deck u b) I Q)) (pull n b Y) := by
  refine ⟨?_,h.2⟩
  intro i a w
  simp only [pad,pull]
  split
  · next hw =>
    obtain ⟨g,hv,hz⟩ := lifted_ok b a hw
    have fee : I.fine i a w ≤ I.fine i a (lifted n b a w) := by
      by_cases e : b ≤ 7
      · rw [early e,early e]
      exact price i a _ _ g (hz (by omega)) hv
    have t := h.1 i a (lifted n b a w)
    simp only [pad,if_pos hv] at t
    exact Or.imp_left (fun le => (advance_le hu ht hn (Direct.agrees u b) q i g hv fee).trans le) t
  exact Or.inl (Nat.zero_le _)

theorem marked_slots (hu : Width u) (hn : n ≤ 28) (ht : b < 11)
    (q : Ordered n Q) (price : Ordered n I)
    (early : b ≤ 7 → ∀ i a w, I.fine i a w = 0)
    (ok : S.Bounds n (advance u b n (Direct.deck u b) I Q)) :
    Covered C (pad n (advance u b n (Direct.deck u b) I Q)) (pull n b (Numeric.Lookup.marked C S)) :=
  use_lift hu hn ht q price early (filled (Y:=⟨fun _ _ _ => C,fun _ _ => C⟩) ok
    ⟨fun _ _ _ => Or.inr le_rfl,fun _ _ => Or.inr le_rfl⟩)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags
