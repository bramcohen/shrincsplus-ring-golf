import Uniform2752LargeFirstReadBoardBase
import Uniform2752LargeFirstReadRowCost

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Board
variable {H B N : Type} {q h : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {c : Change} (x : p.History k t c)
    (first : H → Interval) (ordinary : B → Interval) (endSite : Fin h → ℕ) (date : N → ℕ)

def locations (r : Ticket) : Board t c H B N h → Interval :=
  Sum.elim (Sum.elim first (Sum.elim ordinary (fun i => atPoint 44 (endSite i))))
    (Sum.elim (p.runPoint k t r c x) (fun n => Rank.decline (Event.path k r) (date n)))

variable [Fintype N] [Fintype H] [Fintype B] [DecidableEq H] [DecidableEq B] [DecidableEq N]

def bill (r : Ticket) (q m : ℕ) (rank : H → ℕ) (A : Finset (Board t c H B N h)) :=
  let loc := locations x first ordinary endSite date r
  Donor.cappedDirect (eligible loc) (base k q m date loc rank
    (Reads.runRank t c (p.runPoint k t r c x))) (excess loc) sinks A

theorem bill_nn (r : Ticket) (q m : ℕ) (rank : H → ℕ) (A : Finset (Board t c H B N h)) :
    0 ≤ bill x first ordinary endSite date r q m rank A := by
  unfold bill
  dsimp only
  unfold Donor.cappedDirect
  split
  · exact sum_nonneg fun f _ => Donor.charge_nonneg (base_nn _ _ _ _ _ _ _) (excess_nn _) _ f
  exact le_rfl

end Board

variable {G N L H B : Type} {q h : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
  {S : Finset (Fin q)} {c : Change} (x : p.History k t c)
  {A : Finset (ℕ × ℕ)} (age src : G → ℕ) (endSite : Fin h → ℕ)
  (fallback : Fin q) (labels : L → Fin 11 → Option (Fin q))
  (date : N → ℕ) (near : L → N → Fin q)

variable [Fintype G] [DecidableEq G] [DecidableEq N] [Fintype N] [Subsingleton N]
  [Fintype H] [Fintype B] [DecidableEq H] [DecidableEq B]
  (hide : G → Prop) (m : ℕ)

theorem row_lift (r : Ticket) (S : Finset (Fin q)) (a : G ↪ H) (f : ↥A ↪ B)
    (first : H → Interval) (ordinary : B → Interval) (rank : H → ℕ)
    (mark : ∀ z, first (a z) = atPoint (age z) (src z))
    (paid : ∀ z, ordinary (f z) = atPoint z.val.1 z.val.2)
    (key : ∀ z, rank (a z) = Reads.firstRank (fun y => atPoint (age y) (src y)) z) :
    rowCost (p := p) (x := x) (S := S) (r := r) (A := A)
      age src endSite fallback labels date near hide m ≤
      Board.bill x first ordinary endSite date r q m rank (Board.sources a f) := by
  let loc := Board.locations x first ordinary endSite date r
  let b := p.readRows k t r S c x fallback labels (observationPoint A age src endSite) date near
  have same (z) : loc (Board.lift a f z) = b.loc z := by
    rcases z with (g|u|v)|z
    · exact mark g
    · exact paid u
    · rfl
    · rfl
  rw [rowCost]
  split
  · exact b.lift_bill a f loc _ b.rowNumber m hide
      (Board.base_nn k q m date loc rank (Reads.runRank t c (p.runPoint k t r c x)))
      same (fun z => (b.rate_lift a f m loc rank same key z).le)
  · exact Board.bill_nn ..

#print axioms row_lift
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
