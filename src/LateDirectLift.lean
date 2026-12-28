import LateDirectReset

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags
open Numeric Numeric.Lookup _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def limit (n : ℕ) := if n ≤ 10 then 5 else if n ≤ 13 then 6 else 7

def warm (x t : ℕ) := if x = 0 then t else max 2 t

def lifted (n b a : ℕ) (w : Window) :=
  if b = 0 ∨ w.k+w.x+w.y+w.z < limit n then w else
    {w with z := if a = 2 ∧ b ≤ 7 then n-w.k-w.x-w.y else w.z
            tx := warm w.x w.tx
            ty := warm w.y w.ty
            tz := if a = 3 then warm w.z w.tz else w.tz}

variable {u n b a C : ℕ} {w : Window} {Q Y I : Page} {R : Numeric.Lookup.Rates}

theorem lifted_ok (b a : ℕ) (hw : w.k+w.x+w.y+w.z ≤ n) :
    let v := lifted n b a w
    Raises a w v ∧ v.k+v.x+v.y+v.z ≤ n ∧ (7 < b → w.z = v.z) := by
  have tag (j t : ℕ) : t ≤ warm j t := by unfold warm; split <;> omega
  dsimp only [lifted]
  split
  · exact ⟨⟨rfl,rfl,rfl,Or.inl rfl,le_rfl,le_rfl,le_rfl⟩,hw,fun _ => rfl⟩
  refine ⟨⟨rfl,rfl,rfl,?_,tag ..,tag ..,?_⟩,?_,?_⟩
  · dsimp only
    split
    · exact Or.inr ⟨by omega,by omega⟩
    exact Or.inl rfl
  · dsimp only
    split
    · exact tag ..
    exact le_rfl
  · dsimp only
    split <;> omega
  intro h
  dsimp only
  rw [if_neg (by omega)]

def pull (n b : ℕ) (P : Page) : Page where
  fine i a w := P.fine i a (lifted n b a w)
  pool := P.pool

theorem pull_under (h : Covered C Q Y) (n b : ℕ) :
    Covered C (pull n b Q) (pull n b Y) :=
  ⟨fun i a w => h.1 i a _,h.2⟩

theorem padded (le : PageBelow n Q Y) (h : Covered C Y I) :
    Covered C (pad n Q) I := by
  constructor
  · intro i a w
    simp only [pad]
    split
    · next hw =>
      rcases h.1 i a w with z|z
      · exact Or.inl ((le.fine i a w hw).trans z)
      exact Or.inr z
    exact Or.inl (Nat.zero_le _)
  intro i k
  dsimp only [pad]
  split
  · next hk =>
    rcases h.2 i k with z|z
    · exact Or.inl ((le.pool i k hk).trans z)
    exact Or.inr z
  exact Or.inl (Nat.zero_le _)

theorem pull_ok (val : Numeric.Lookup.Valid R) (hu : Width u) (hn : n ≤ 28) (hb : b ≠ 0) (ht : b < 11)
    (q : Ordered n Q) (f : Free Q) (price : Ordered n I)
    (early : b ≤ 7 → ∀ i a w, I.fine i a w = 0) :
    PageBelow n (advance u b n (Direct.deck u b) I Q) (pull n b (jump R u b n I (pad n Q))) := by
  have ok := Direct.agrees u b
  have l := advance_mono_page hu hn ok I (pad_le n Q)
  have r := jump_ok val hu hn hb (reset_ok q f) I
  constructor
  · intro i a w hw
    obtain ⟨g,h,z⟩ := lifted_ok b a hw
    have fee : I.fine i a w ≤ I.fine i a (lifted n b a w) := by
      by_cases e : b ≤ 7
      · rw [early e,early e]
      exact price i a _ _ g (z (by omega)) h
    exact (advance_le hu ht hn ok q i g h fee).trans
      ((l.fine i a _ h).trans (r.fine i a _ h))
  intro i k hk
  exact (l.pool i k hk).trans (r.pool i k hk)

theorem recover (val : Numeric.Lookup.Valid R) (hu : Width u) (hn : n ≤ 28) (hb : b ≠ 0) (ht : b < 11)
    (q : Ordered n Q) (f : Free Q) (price : Ordered n I)
    (early : b ≤ 7 → ∀ i a w, I.fine i a w = 0) (cov : Covered C (pad n Q) Y) :
    Covered (threshold u b n C) (pad n (advance u b n (Direct.deck u b) I Q))
      (pull n b (jump R u b n I Y)) :=
  padded (pull_ok val hu hn hb ht q f price early)
    (pull_under (jump_under cov R I hb) n b)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags
