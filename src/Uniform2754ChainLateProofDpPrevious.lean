import Uniform2754ChainLateProofTraceMass

/-! A restart consumes the most recent earlier visit on that lane. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {p : Profile} {x : Ticket} {y : Bucket n} {z : Trace n j}
variable (z : Trace n j) (i : Fin n)

def previous : ℕ → ℕ
  | 0 => 0
  | t+1 => if seen z i (t+1) then t+1 else previous t

def startsAt (t : ℕ) := ∃ h : t < j+1, i ∈ (z ⟨t,h⟩).2

theorem starts_seen {t : ℕ} (h : startsAt z i t) : seen z i (t+1) := by
  obtain ⟨ht,m⟩ := h
  rw [seen]
  exact ⟨ht,mem_union.mpr (.inr m)⟩

theorem previous_spec (t : ℕ) :
    previous z i t ≤ t ∧ seen z i (previous z i t) ∧
      ∀ u ≤ t, seen z i u → u ≤ previous z i t := by
  induction t with
  | zero => simp [previous,seen]
  | succ t ih =>
    rw [previous]
    split
    next h => exact ⟨le_rfl,h,fun _ l _ => l⟩
    next h =>
      refine ⟨by omega,ih.2.1,?_⟩
      intro u hi hit
      have ne : u ≠ t+1 := fun e => h (e ▸ hit)
      exact ih.2.2 u (by omega) hit

theorem previous_lt {t u : ℕ} (h : startsAt z i t) (lt : t < u) :
    previous z i t < previous z i u := by
  have a := (previous_spec z i t).1
  have b := (previous_spec z i u).2.2 _ lt (starts_seen z i h)
  omega

theorem previous_before_end {t : ℕ} (h : startsAt z i t) :
    previous z i t < finish z i := by
  have a := (previous_spec z i t).1
  have m : t+1 ≤ finish z i := by
    have ht := h.choose
    exact le_sup (f:=id) (mem_filter.mpr
      ⟨mem_range.mpr (by omega : t+1 < j+2),starts_seen z i h⟩)
  omega

def debit (f : ℕ → ℚ) (t : ℕ) :=
  if startsAt z i t ∧ 0 < previous z i t then f (previous z i t - 1) else 1

theorem debit_le (f : ℕ → ℚ) (hf : ∀ t, 1 ≤ f t) :
    (∏ t ∈ range (j+1), debit z i f t) ≤ ∏ t ∈ range (j+1), f t := by
  let S := (range (j+1)).filter (fun t => startsAt z i t ∧ 0 < previous z i t)
  let g := fun t => previous z i t - 1
  have sub : S.image g ⊆ range (j+1) := by
    rintro _ h
    obtain ⟨t,m,rfl⟩ := mem_image.mp h
    have lt := mem_range.mp (mem_filter.mp m).1
    have a := (previous_spec z i t).1
    exact mem_range.mpr (by unfold g; omega)
  have inj : Set.InjOn g (↑S) := by
    intro t h u l e
    obtain ⟨hit,pos⟩ := (mem_filter.mp h).2
    obtain ⟨seenU,posU⟩ := (mem_filter.mp l).2
    unfold g at e
    rcases lt_trichotomy t u with lt | same | gt
    · have := previous_lt z i hit lt
      omega
    · exact same
    · have := previous_lt z i seenU gt
      omega
  have b := prod_le_prod_of_subset_of_one_le (f:=f) sub
    (fun t _ => zero_le_one.trans (hf t)) (fun t _ _ => hf t)
  rw [prod_image inj] at b
  unfold debit
  rw [←prod_filter]
  exact b

#print axioms debit_le
#print axioms previous_before_end
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
