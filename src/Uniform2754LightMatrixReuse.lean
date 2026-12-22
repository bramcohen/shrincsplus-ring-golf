import Uniform2754LightMatrixKernels
import Uniform2754LightTicketReuse

/-! UNTESTED. An exact ticket table for a shared menu needs only one terminal value in addition to the continuation checks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open _root_.Uniform2754.LightMatrixBank
open _root_.Uniform2754.LightKernelWords

def reusedTicket (K : LaneTable) (last : ℕ → ℕ → ℕ → ℕ) : LaneTable :=
  fun k n e => ticketCell (K k n e) (last k n e) (k+n)

theorem MatrixValid.reused {u b q : ℕ} {M : Bank} {p : Menu} {K : Bool → LaneTable}
    (ok : MatrixValid u b q M) (tiles : ContinuationTiles M q p K)
    (last : ℕ → ℕ → ℕ → ℕ)
    (tails : ∀ k ≤ q, ∀ n ≤ q-k, ∀ e ≤ n,
      last k n e = ticketTail M p k n e (min (k+n) 2)) :
    KernelValid u b q p false false (reusedTicket (K false) last) := by
  apply KernelValid.of_words (_root_.Uniform2754.LightMatrixBank.ticket M) ok.ticketWords
  intro k hk n hn e he
  have saved := tiles false k hk n hn e he
  rw [shortCheck_eq] at saved
  simp only [_root_.Uniform2754.LightKernelWords.check, List.all_eq_true,
    List.mem_range, beq_iff_eq] at saved ⊢
  intro g hg d hd
  rw [reusedTicket, tails k hk n hn e he, ← ticketCell_eq]
  unfold ticketCell
  rw [saved g hg d hd]

#print axioms MatrixValid.reused
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
