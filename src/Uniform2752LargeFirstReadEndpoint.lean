import Uniform2752LargeFirstReadValidity
import Uniform2752LargeFirstReadCompulsory
import Uniform2752LargeFirstExitShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)

variable (guard : P → Bool)

theorem assigned_fixed (d : Fixed c) (l : Fin q) (fallback : Fin q) :
    fixedLabel c (BoundaryFrame.assign l c) fallback d = l := by
  have pos := d.2.isLt
  unfold fixedLabel BoundaryFrame.assign
  cases he : compulsory c d.1 with
  | some _ => rfl
  | none => simp [must,he] at pos

theorem safe_at_marker (i : I) (z : P) (l : Fin q) (e : Bool)
    (labels : b.labels i = BoundaryFrame.assign l c)
    (tie : ((paths45 k (b.tape i) (b.obs z i)).site (b.point z).start).val =
      Rank.arrivalSite (Event.path k r) (b.point z).start →
      (b.point z).start < 44 ∧ b.obs z i = l ∧
      (e = true → c = .forced (b.point z).start) ∧
      decide ((paths45 k (b.tape i) (b.obs z i)).dir (b.point z).start =
        !((Event.path k r).dir (b.point z).start)) = e) : b.Safe i z := by
  intro hit
  obtain ⟨date,hl,force,bit⟩ := tie hit
  cases e with
  | false =>
    left
    generalize (paths45 k (b.tape i) (b.obs z i)).dir (b.point z).start = u at *
    generalize (Event.path k r).dir (b.point z).start = v at *
    cases u <;> cases v <;> simp_all
  | true =>
    obtain ⟨d⟩ := forced_exists _ (force rfl)
    exact Or.inr ⟨d,(forced_start (x := x) (r := r) d _ date (force rfl)).symm,
      by rw [labels,assigned_fixed,hl]⟩

#print axioms safe_at_marker
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
