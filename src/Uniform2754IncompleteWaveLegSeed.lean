import Uniform2754IncompleteWaveLegNext
import Uniform2754IncompleteWaveSeed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteRows (Roots)
open Terminal

namespace Leg
variable {ι : Type} {R : Roots}

def endFee (l : Leg n) (R : Roots) (x y : Entry n) : ℚ≥0 :=
  let p := rates R 0 0 0
  ⟨x.bill p 0 l.c.I ∅
    (lastBill p 4 (finish p) (x.next l.c.I) (x.remaining l.c.Z) ∅ y),
    x.billNN _ _ _ _ (lastNN ..)⟩

structure EndFits (l : Leg n) (bs : List Bool) (x y : Entry n) : Prop where
  empty : l.c.X = ∅
  one : x.valid 36 bs 36 false l.c.I l.c.Z ∅
  two : y.valid 36 bs 40 false (x.next l.c.I) (x.remaining l.c.Z) ∅

theorem endLe (l : Leg n) (ok : Terminal.Rates R) (check : SeedChecks) (bs : List Bool)
    (small : n ≤ 28) (A : Finset ι) (x y : ι → Entry n)
    (fits : ∀ j ∈ A, l.EndFits bs (x j) (y j))
    (inj : ∀ j ∈ A, ∀ r ∈ A, (x j).agrees (x r) → (y j).agrees (y r) → j = r) :
    ∑ j ∈ A, l.endFee R (x j) (y j) ≤ l.nextFee 32 := by
  rcases A.eq_empty_or_nonempty with h|⟨a,ha⟩
  · rw [h,sum_empty]; exact zero_le
  rw [l.seedEq (fits a ha).empty]
  have d := seedBound ok check bs l.c.I l.c.Z small l.c.unpaid A x y
    (fun j hj => (fits j hj).one) (fun j hj => (fits j hj).two) inj
  change ((∑ j ∈ A, l.endFee R (x j) (y j) : ℚ≥0) : ℚ) ≤
    (((l.c.Z.card.factorial : ℚ≥0) * _root_.Uniform2754.IncompleteSeedForm.virt l.c.I.card l.c.Z.card : ℚ≥0) : ℚ)
  push_cast
  exact d

#print axioms endLe
end Leg
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
