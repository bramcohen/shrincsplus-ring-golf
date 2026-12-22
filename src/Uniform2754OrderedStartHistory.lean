import Uniform2754OrderedStartExposure

namespace Uniform2754.OrderedStart.Pivot
open Finset
open _root_.Short2755.Primary.RootGame.Alias29
open _root_.Alias29.Digest (Ticket)
open Reentry Contacts Reentry.Uniform2754.HighSource
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option Elab.async false

variable {n j b : ℕ} {k : Fin 3} {P : Ticket → Prop} {H : Fin n → Ticket → Prop}
    {xs : List (Cover.Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)}

def prior (k : Fin 3) (j : ℕ) (w : Contacts.Path)
    (xs : List (Cover.Mark (Fin n))) (H : Fin n → Ticket → Prop)
    (i : Fin n) (x : Ticket) := H i x ∧ seen k w j xs i x

theorem relativeHistory (e : Cover.Complete f p (j+1) 11 xs)
    (hj : j < 26) (lo : j+1+10 ≤ b) (hi : b ≤ 46)
    (target : Exposed k (j+1) P) (past : ∀ i, Exposed k (j+1) (H i))
    (w : Contacts.Path) (R : Finset (Fin n)) (δ : Fin n → Site) :
    ∑ z, siteMass k P b z * ∏ i ∈ R,
      siteMass k (prior k j w xs H i) b (z + δ i) ≤
      base (b-(j+1)) ^ R.card * factor (fun i => excess (b-(j+1)) (depth xs i)) R := by
  refine shifted R (b-(j+1)) (depth xs) (fun i _ => by have := bounded e i; omega)
    (siteMass k P b) (fun i => siteMass k (prior k j w xs H i) b)
    (fun i => Equiv.addRight (δ i)) (siteMassBound target (by omega) hi)
    (massTotal k P b) ?_ ?_ (fun i _ => massTotal k _ b)
  · intro i _ z
    unfold siteMass weight
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  intro i _ z
  rw [Nat.sub_sub]
  have pre : Exposed k (j+1+depth xs i) (prior k j w xs H i) :=
    ((past i).later (by omega)).both (seenExposure e hj k w i)
  exact siteMassBound pre (by have := bounded e i; omega) hi z

/-- The marker conditions are included in the price. Earlier histories
may leave the target site and any unmarked owner site unspecified. -/
theorem historySum (e : Cover.Complete f p (j+1) 11 xs)
    (hj : j < 26) (lo : j+1+10 ≤ b) (hi : b ≤ 46)
    (target : Exposed k (j+1) P) (past : ∀ i, Exposed k (j+1) (H i))
    (w : Contacts.Path) (Q : Finset (Fin n)) (h : ℕ)
    (δ : Finset (Fin n) → Fin n → Site) :
    ∑ R ∈ Q.powersetCard h, ∑ z, siteMass k P b z * ∏ i ∈ R,
      siteMass k (prior k j w xs H i) b (z + δ R i) ≤
      base (b-(j+1)) ^ h * ((Q.card.choose h : ℚ) +
        corrections Q.card h xs.toFinset (fun z => excess (b-(j+1)) z.i)) := by
  let D := b-(j+1)
  have live (i : Fin n) (_ : i ∈ Q) (ne : excess D (depth xs i) ≠ 0) :
      slot xs i ∈ xs.toFinset ∧ (slot xs i).key = i ∧
        excess D (slot xs i).i = excess D (depth xs i) := by
    have pos : 0 < depth xs i := by
      by_contra! neg
      exact ne (by simp [excess,show min D 11 + depth xs i - D = 0 by omega])
    obtain ⟨a,o,d⟩ := liveSlot i pos
    exact ⟨a,o,congrArg (excess D) d⟩
  have hsum := marked Q xs.toFinset h (fun i => excess D (depth xs i))
    (fun z => excess D z.i) (fun _ _ => excessNN _ _) (slot xs) Cover.Mark.key live
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (pow_nonneg (baseNN _) _))
  rw [mul_sum]
  apply sum_le_sum
  intro R hr
  have q := relativeHistory e hj lo hi target past w R (δ R)
  rw [(mem_powersetCard.mp hr).2] at q
  exact q

#print axioms historySum
end
end Uniform2754.OrderedStart.Pivot
