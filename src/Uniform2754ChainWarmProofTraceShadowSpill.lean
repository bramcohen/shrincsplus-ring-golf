import Uniform2754ChainWarmProofTraceLight
import Mathlib.Data.Nat.Basic

namespace WarmCore.Intake.Light
open Token

/-- Only the retained and rejected branches may use the shortened cube.
The spill and old-mass projections still use the full stage. -/
def limitRows (D : Cube) : Cube := fun l =>
  if l ≤ 9 then D l else fun _ _ => 0

def Setup.limited (s : Setup) : Setup :=
  { s with first := limitRows s.first, middle := limitRows s.middle }

theorem Setup.limited_stage (s : Setup) (n : ℕ) :
    s.limited.stage n = limitRows (s.stage n) := by
  unfold Setup.stage Setup.limited
  split <;> rfl

theorem Setup.limited_read (s : Setup) (n : ℕ) (W : Occupancy)
    (k i g c F G C : ℕ) (h : k+i ≤ 9) :
    read (s.limited.rank n W) k i g c F G C = read (s.rank n W) k i g c F G C := by
  have e : pairs (s.limited.stage n) (k+i) = pairs (s.stage n) (k+i) := by
    rw [limited_stage]
    funext a b
    simp only [pairs, limitRows, if_pos h]
  simp only [read, Setup.rank, rows, Flow.price, Flow.memo_eq, e]
  rfl

theorem Setup.limited_state (s : Setup) (n : ℕ) :
    s.limited.state n = s.state n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Setup.state, Setup.state, ih]
    funext k i g c F G C
    unfold clip
    split
    · rfl
    next h =>
      simp only [Flow.trim, limited_read s n _ k i g c F G C (by omega)]
      rfl

theorem Setup.limited_reject (s : Setup) (n : ℕ) :
    reject (s.limited.state (n+1)) (s.limited.rank n (s.limited.state n)) =
    reject (s.state (n+1)) (s.rank n (s.state n)) := by
  rw [limited_state, limited_state]
  funext k i g c F G C
  unfold reject
  split
  next h => exact s.limited_read _ _ _ _ _ _ _ _ _ h.1
  · rfl

private theorem mono_addN {f g : ℕ → ℕ} (m : ℕ) (h : ∀ i < m, f i ≤ g i) :
    addN f m ≤ addN g m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [addN, addN]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h m (by omega))

theorem mono_projection (q k : ℕ) (D : Cube) {u v : ℕ → ℕ}
    (h : ∀ i ≤ q, u i ≤ v i) (j : ℕ) :
    projection q k D u j ≤ projection q k D v j := by
  apply mono_addN
  intro l hl
  apply mono_addN
  intro a _
  apply mono_addN
  intro b _
  split
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (h l (by omega)))
  · exact Nat.le_refl _

theorem mono_spill (q : ℕ) (D : Cube) {u v : ℕ → ℕ}
    (h : ∀ i ≤ q, u i ≤ v i) (j : ℕ) :
    spill q D u j ≤ spill q D v j := by
  unfold spill
  split
  · exact Nat.le_refl _
  apply mono_addN
  intro l hl
  apply mono_addN
  intro a _
  apply mono_addN
  intro b _
  split
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (h l (by omega)))
  · exact Nat.le_refl _

private theorem mono_up {x y : ℕ} (h : x ≤ y) (d u : ℕ) : up x d u ≤ up y d u :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right u h) _)

/-- B receives rejected mass, U retained mass, V the successive pooled caps.
Root erasures are charged using all original degrees. -/
theorem Setup.old_bound (s : Setup) (B U V : ℕ → ℕ → ℕ)
    (root : ∀ k ≤ s.q, up (erased s.q s.u (s.state 0) k) (s.u^s.q*2^500) (2^192) ≤ V 0 k)
    (loss : ∀ n < 6, ∀ k ≤ s.q,
      gross (reject (s.limited.state (n+1)) (s.limited.rank n (s.limited.state n))) s.q k ≤ B n k)
    (retained : ∀ n < 6, ∀ k ≤ s.q, gross (eligible (s.limited.state n)) s.q k ≤ U n k)
    (step : ∀ n < 6, ∀ k ≤ s.q, B n k +
      (up (projection s.q 26 (s.stage n) (V n) k) (2^500) 1 +
       up (spill s.q (s.stage n) (U n) k) (2^500) 1) ≤ V (n+1) k)
    (n : ℕ) (hn : n ≤ 6) : ∀ k ≤ s.q, s.old n k ≤ V n k := by
  induction n with
  | zero => exact root
  | succ n ih =>
    intro k hk
    have hl := loss n hn k hk
    rw [limited_reject] at hl
    have hu := retained n hn
    rw [limited_state] at hu
    rw [Setup.old]
    exact Nat.le_trans (Nat.add_le_add hl
      (Nat.add_le_add (mono_up (mono_projection _ _ _ (ih (by omega)) k) _ _)
        (mono_up (mono_spill _ _ hu k) _ _))) (step n hn k hk)

#print axioms Setup.limited_state
#print axioms Setup.limited_reject
#print axioms Setup.old_bound
end WarmCore.Intake.Light
