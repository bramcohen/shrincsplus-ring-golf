import Uniform2752MarkedMiddle
import Uniform2752MarkedSites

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

theorem site_rate {X : Type} {u : ℕ} {p : X → Path} {key : X → Fin u}
    (auth : Authentic p key) (S : Finset X) (s n : ℕ) (h : s+n ≤ 44)
    (a b : Site) (left : ∀ x ∈ S, (p x).site s = a)
    (right : ∀ x ∈ S, (p x).site (s+n) = b)
    {d e : ℕ} (first : ceiling (u*2^s) * d ≤ u*2^s)
    (second : ceiling (2^n) * e ≤ 2^n) :
    S.card * (d*e) ≤ u*2^44 := by
  refine (Nat.mul_le_mul_right _ (site_count auth S s n h a b left right)).trans ?_
  calc
    _ = (ceiling (u*2^s) * d) * (ceiling (2^n) * e) * 2^(44-(s+n)) := by ac_rfl
    _ ≤ u*2^s * 2^n * 2^(44-(s+n)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul first second)
    _ = _ := by rw [mul_assoc u, ← pow_add, mul_assoc, ← pow_add, Nat.add_sub_of_le h]

private theorem lift_rate {T X Y : Type} [Fintype T] [Fintype X] [Fintype Y]
    (f : T ≃ X × Y) (S : Finset T) (A : Finset X) {d : ℕ}
    (sub : ∀ x ∈ S, (f x).1 ∈ A) (cap : A.card * d ≤ Fintype.card X) :
    S.card * d ≤ Fintype.card T := by
  have count : S.card ≤ (A ×ˢ (univ : Finset Y)).card :=
    card_le_card_of_injOn f (fun x hx => mem_product.mpr ⟨sub x hx,mem_univ _⟩)
      f.injective.injOn
  rw [card_product,card_univ] at count
  rw [Fintype.card_congr f,Fintype.card_prod]
  refine (Nat.mul_le_mul_right d count).trans ?_
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ cap

theorem ticket_rate (k : Fin 3) (S : Finset Ticket) (s n : ℕ) (h : s+n ≤ 44)
    (a b : Site) (left : ∀ x ∈ S, (Event.path k x).site s = a)
    (right : ∀ x ∈ S, (Event.path k x).site (s+n) = b)
    {d e : ℕ} (first : ceiling (Event.width k*2^s) * d ≤ Event.width k*2^s)
    (second : ceiling (2^n) * e ≤ 2^n) :
    S.card * (d*e) ≤ Fintype.card Ticket := by
  let A := S.image (fun x => (draw k x).1)
  refine lift_rate (draw k) S A (fun x hx => mem_image_of_mem _ hx) ?_
  rw [coreSize]
  refine site_rate (canonical k) A s n h a b ?_ ?_ first second
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (drawSite k x s (by omega)).trans (left x hx)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (drawSite k x (s+n) h).trans (right x hx)

end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
