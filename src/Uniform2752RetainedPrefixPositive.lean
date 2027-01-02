import Uniform2752RetainedPrefixTape

/-! A witnessed transition has nonzero charge. Follow a single
observed tape to prove this, independently of counting the full
class of records with the same prefix. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Contacts Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

variable {I L : Type} [DecidableEq L] {u n : ℕ}
    (hw : u ≤ 2049) (o : Fin u) (B : Finset L)

theorem point_positive (width : 2 ≤ u) (l : L) (d : Last) (y : Tape45 u) (M : ℚ)
    (old : tapeBound hw o B l d {y} M) : 0 < M := by
  have h := (tapeLaw hw o B).total l d M {y} old
  rw [sum_singleton] at h
  refine lt_of_lt_of_le ?_ h
  change 0 < unitMass (u := u) B l / 2^45
  have pos : (0:ℚ) < ((u-1 : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt width
  unfold unitMass
  split <;> positivity

theorem charge_ne (width : 2 ≤ u) (v : L → Tape45 u)
    (same : ∀ l, (v l).1 = o ↔ l ∈ B)
    (pick : Fin n → L) (last : ℕ → L → Last) (cost : Fin n → ℚ)
    (startAt : last 0 = initial o B)
    (stay : ∀ t : Fin n, ∀ l, l ≠ pick t → last (t.val+1) l = last t.val l)
    (step : ∀ t : Fin n, let l := pick t
      ∀ M, tapeBound hw o B l (last t.val l) {v l} M →
        tapeBound hw o B l (last (t.val+1) l) {v l} (M * cost t))
    (t : Fin n) : cost t ≠ 0 := by
  have existsCap (k : ℕ) (hk : k ≤ n) (l : L) :
      ∃ M, tapeBound hw o B l (last k l) {v l} M := by
    induction k with
    | zero =>
      rw [startAt]
      refine ⟨1,start hw o B l _ ?_⟩
      intro y hy
      rw [mem_singleton.mp hy]
      exact same l
    | succ k ih =>
      let r : Fin n := ⟨k,hk⟩
      obtain ⟨M,old⟩ := ih (by omega)
      by_cases e : l = pick r
      · subst l
        exact ⟨_,step r M old⟩
      rw [show last (k+1) l = last k l from stay r l e]
      exact ⟨_,old⟩
  obtain ⟨M,old⟩ := existsCap t.val t.isLt.le (pick t)
  have h := point_positive hw o B width _ _ _ _ (step t M old)
  intro eq
  rw [eq,mul_zero] at h
  exact lt_irrefl _ h

#print axioms charge_ne
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
