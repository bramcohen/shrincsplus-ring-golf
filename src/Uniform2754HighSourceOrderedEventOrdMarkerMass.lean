import Uniform2754HighSourceOrderedEventOrdMarkerSum

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker
namespace Block

def pick (p : Phase) (x : Res) (n : ℕ) : Mark :=
  (safe p x, ⟨min 8 n,by omega⟩)

def atom (p : Phase) (a : Mark) : Value :=
  fun x n => if pick p x n = a then 1 else 0

def row (B : Block) (p : Phase) (fee : Fin 4 → ℚ) : WindowRow :=
  ⟨p,fee,fun a => B.weight (atom p a)⟩

theorem expansion (B : Block) (p : Phase) (fee : Fin 4 → ℚ)
    (w : Mark → ℚ) (v : Value)
    (h : ∀ x n, n ≤ B.rates.length → v x n = w (pick p x n)) :
    Expansion w (B.weight v) (B.row p fee).mass := by
  refine Expansion.many (f := B.fees.applyDays v [0,1,2,3])
    (m := fun a => B.fees.applyDays (atom p a) [0,1,2,3]) B.rates (fun _ => false) 0 ?_
  intro x n hn
  rw [zero_add] at hn
  suffices ∀ ds y, Expansion w (B.fees.applyDays v ds y n)
      (fun a => B.fees.applyDays (atom p a) ds y n) from this _ x
  intro ds
  induction ds with
  | nil =>
    intro y
    change Expansion w (v y n) (fun a => atom p a y n)
    rw [h y n hn]
    exact Expansion.point _
  | cons d ds ih =>
    intro y
    exact ((ih y).mul (B.fees.nn d)).add ((ih (paid d y)).mul (sub_nonneg.mpr (B.fees.le d)))

#print axioms expansion
end Block
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
