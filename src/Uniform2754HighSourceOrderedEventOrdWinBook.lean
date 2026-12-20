import Uniform2754HighSourceOrderedEventOrdWinTable
import Uniform2754HighSourceOrderedEventOrdWinTargets

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} [Fintype α]

structure BookRow (book : α → Fin 4 → ℕ) (i : α) (r : RankRow α) (c : Bool) : Prop where
  start : ∀ u, (r.choice u).companion = c
  mass : ∀ u, r.mass u = 1 / Fintype.card α
  compare : ∀ u d, (r.choice u).pattern d = decide (book i d ≤ book u d)

variable (k : Fin 3) (a : ℕ) (p : Phase) (m n : ℕ) (paid : Res)
  (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (g : ℕ)

def bookPay (w : Days → ℚ) :=
  ∑ S : Res, winPay k a p (forcedMask p S) m n w w
    (fun j => tail (min 16 (g+j))) * multiplier p paid fee S

theorem book_average (book : α → Fin 4 → ℕ) (c b : α → RankRow α)
    (hc : ∀ i, BookRow book i (c i) true) (hb : ∀ i, BookRow book i (b i) false) :
    avg (fun i => meanTable k a p paid fee tail g
        (List.replicate m (c i) ++ List.replicate n (b i))) =
      targetMix (fun i => frequency (book i) book) (bookPay k a p m n paid fee tail g) := by
  rw [←avg_targets]
  apply congrArg avg
  funext i
  rw [win_table k a p m n (c i) (b i) (hc i).start (hb i).start,
    uniform_frequency (c i) (book i) book (hc i).mass (hc i).compare,
    uniform_frequency (b i) (book i) book (hb i).mass (hb i).compare]
  rfl

#print axioms book_average
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
