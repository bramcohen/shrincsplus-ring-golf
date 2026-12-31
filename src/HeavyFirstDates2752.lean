import HeavyFirstSource2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff

attribute [local irreducible] Finset.univ
set_option maxRecDepth 18000

namespace FirstSource
open Contacts.Sieve Contacts.Sieve.Large Contacts.Sieve.Small FirstCover
open Histories.MarkerTerms

variable (P : Price) (k : Fin 3) {q : ℕ} (e j : ℕ) (a : Bucket q) (r : Ticket)

def marked (b : Bool) :=
  if (source P k q).gate j a r ∧ atPeak k false (decide (k.val = 1 ∧ q = 29)) e a r
  then (source P k q).charge e j b a r else 0

theorem pointwise (lo : 29 ≤ q) (hi : q ≤ 45) (hj : j < 36) :
    (if deepAt j k q a r ∧ atPeak k false (decide (k.val = 1 ∧ q = 29)) e a r
      then (1 : ℚ) else 0) ≤ ∑ b, marked P k e j a r b := by
  have pos : ∀ b ∈ (univ : Finset Bool), 0 ≤ marked P k e j a r b := by
    intro b _
    unfold marked
    split
    · exact charge_nn P k e j a r b
    exact le_rfl
  split
  · rename_i h
    obtain ⟨b,hit⟩ := covers P k e j a r lo hi hj h.1
    refine le_trans ?_ (single_le_sum pos (mem_univ b))
    rw [marked,if_pos ⟨entered P k j a r h.1,h.2⟩]
    exact hit
  exact sum_nonneg pos

theorem dates (lo : 29 ≤ q) (hi : q ≤ 45) :
    (∑ j ∈ Ico 26 36, prob q (fun a r =>
      deepAt j k q a r ∧ allowed (physical k q) a r)) ≤ WordTariff.terms (source P k q) k := by
  rw [date_partition k (decide (k.val = 1 ∧ q = 29))]
  unfold WordTariff.terms
  refine sum_le_sum fun e _ => sum_le_sum fun j hj => ?_
  obtain ⟨low,high⟩ := mem_Ico.mp hj
  have supp : ∀ b : Bool, (b = true → 7-k.val ≤ j+2) := by intro b _; omega
  refine le_trans (b := ∑ b, avg fun a : Bucket q => avg fun r : Ticket => marked P k e j a r b) ?_ ?_
  · rw [← avg_fsum (univ : Finset Bool)
      (fun a : Bucket q => fun b => avg fun r : Ticket => marked P k e j a r b)]
    apply InteriorFold.Law.avg_mono
    intro a
    rw [← avg_fsum (univ : Finset Bool) (fun r : Ticket => fun b => marked P k e j a r b)]
    exact InteriorFold.Law.avg_mono (fun r => pointwise P k e j a r lo hi high)
  apply le_of_eq
  refine sum_congr rfl fun b _ => ?_
  rw [if_pos (supp b)] <;> rfl
#print axioms pointwise
#print axioms dates
end FirstSource
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
