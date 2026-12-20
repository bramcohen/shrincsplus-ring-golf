import Uniform2754HighSourceOrderedEventOrdBellmanBackward

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

structure Increasing (F : Res → Bool → ℚ) : Prop where
  mask : ∀ m n : Res, (∀ i, m i = true → n i = true) → ∀ c, F m c ≤ F n c
  companion : ∀ m, F m false ≤ F m true

variable (k : Fin 3)

theorem update_sub {m n : Res} (h : ∀ i, m i = true → n i = true) (d : Fin 4)
    {u v : Bool} (e : u = true → v = true) :
    ∀ i, Function.update m d u i = true → Function.update n d v i = true := by
  intro i
  by_cases hi : i = d
  · subst i
    simpa using e
  simpa [Function.update_apply,hi] using h i

theorem update_more {F : Res → Bool → ℚ} (h : Increasing F) (m : Res) (d : Fin 4)
    (b c : Bool) :
    F (Function.update m d false) c ≤ F (Function.update m d b) c :=
  h.mask _ _ (update_sub (m := m) (n := m) (fun _ a => a) d (by simp)) c

theorem away_mono {b r s b' r' s' : ℚ} (t : ℕ)
    (hb : b ≤ b') (hr : r ≤ r') (hs : s ≤ s') :
    let f := dailyRate k t
    (1-3*f)*b + 2*f*r + f*s ≤ (1-3*f)*b' + 2*f*r' + f*s' := by
  dsimp only [dailyRate]
  split <;> linarith

theorem here_above {b r s u : ℚ} (t : ℕ)
    (hr : b ≤ r) (hs : b ≤ s) (hu : s ≤ u) :
    let f := dailyRate k t
    (1-3*f)*b + 2*f*r + f*s ≤ (r+u)/2 := by
  dsimp only [dailyRate]
  split <;> linarith

#print axioms here_above
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
