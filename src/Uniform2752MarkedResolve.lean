import Uniform2752MarkedMiddle

/-!
# A necessary single-helper test before the middle dates

At turn 24 take either parent of the sibling, or either parent of
its false child one turn later. At turn 5, 4 or 3, the helper and
target are below 512, and either test forces equality of their sites.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

def resolves (x w : Path) (t : ℕ) : Prop :=
  Pair (x.site t) (Sibling w t) ∨
  Pair (x.site (t+1)) (step (Sibling w t) false)

private theorem small_parent {x y : Site} {b : Bool}
    (hx : x.val < 1024) (hy : y.val < 1024) (h : Pair x (step y b)) : x = y := by
  obtain ⟨c, e⟩ : ∃ c, step x c = step y b := by
    rcases h with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩
  have z := congrArg Fin.val e
  have ub (d : Bool) : d.toNat ≤ 1 := by cases d <;> decide
  have bx := ub c
  have by' := ub b
  simp only [step] at z
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at z
  exact Fin.ext (by omega)

private theorem small_step {x : Site} (h : x.val < 512) (b : Bool) :
    (step x b).val < 1024 := by
  have : b.toNat ≤ 1 := by cases b <;> decide
  exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

theorem resolves_small (x w : Path) (t : ℕ)
    (hx : (x.site t).val < 512) (hw : (w.site t).val < 512)
    (h : resolves x w t) : x.site t = w.site t := by
  have first : Pair (x.site t) (Sibling w t) := by
    rcases h with hit | hit
    · exact hit
    · rw [x.follows] at hit
      have he := small_parent (small_step hx _) (small_step hw _) hit
      unfold Sibling
      rw [← he]
      exact pairStep _ _
  exact small_parent (by omega) (by omega) first

theorem path_lt (w : Path) (m : ℕ) (start : (w.site 0).val < m) (t : ℕ) :
    (w.site t).val < m * 2^t := by
  induction t with
  | zero => simpa using start
  | succ t ih =>
    rw [w.follows, pow_succ, ← mul_assoc]
    have : (w.dir t).toNat ≤ 1 := by cases w.dir t <;> decide
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

theorem before_middle {k : Fin 3} {q j : ℕ} {a : Bucket q} {r : Ticket}
    (h : deepAt j k q a r) (t : ℕ) (ht : t < j) :
    ∃ l, resolves (Event.path k (a l)) (Event.path k r) t := by
  rcases h.2.2.2.2 t ht with (visit | send) | imm
  · obtain ⟨l, hl⟩ := visit
    refine ⟨l, Or.inl ?_⟩
    change (Event.path k (a l)).site (t+1) = _ at hl
    rw [← hl, Path.follows]
    exact pairStep _ _
  · obtain ⟨l, hl, _⟩ := send
    refine ⟨l, Or.inl ?_⟩
    rw [← hl]
    exact pairStep _ _
  · obtain ⟨l, hl⟩ := imm false
    exact ⟨l, Or.inr hl⟩

def resolution (k : Fin 3) (r : Ticket) (b : Fin 10) : Finset Ticket :=
  univ.filter fun x => if b.val < 2 then resolves (Event.path k x) (Event.path k r) 24
    else (Event.path k x).site (5-k.val) = (Event.path k r).site (5-k.val)

theorem necessary_resolution {k : Fin 3} {q j : ℕ} {a : Bucket q} {r : Ticket}
    (h : deepAt j k q a r) (hj : 26 ≤ j) (b : Fin 10) :
    ∃ l, a l ∈ resolution k r b := by
  by_cases hb : b.val < 2
  · obtain ⟨l, hl⟩ := before_middle h 24 (by omega)
    refine ⟨l, ?_⟩
    simp only [resolution, mem_filter, mem_univ, true_and, if_pos hb]
    exact hl
  · have small (x : Ticket) : ((Event.path k x).site (5-k.val)).val < 512 := by
      have e : ∀ i : Fin 3, Event.width i * 2^(5-i.val) = 512 := by decide +kernel
      rw [← e k]
      exact path_lt _ _ (Event.owner k x).isLt _
    obtain ⟨l, hl⟩ := before_middle h (5-k.val) (by omega)
    refine ⟨l, ?_⟩
    simp only [resolution, mem_filter, mem_univ, true_and, if_neg hb]
    exact resolves_small _ _ _ (small (a l)) (small r) hl

end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
