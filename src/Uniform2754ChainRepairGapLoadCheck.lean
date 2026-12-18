import Uniform2754ChainRepairGapLoadRows
import Uniform2754ChainRepairGapLoadWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {n u b : ℕ} {g : Fin n → Status} {w : Window}

structure PackedCheck (n u : ℕ) (b : Fin 11) (c : ℕ) (V : Summary → ℕ → ℚ)
    (Q : ℕ → Scalar) : Prop where
  last : ∀ i j w s,FitsSummary n w s → shortTable u n b c i (V s) s ≤ Q b.val i j w
  next : ∀ a,a < b.val → ∀ i j w s,FitsSummary n w s →
    longTable u a n w i j (Q (a+1)) s ≤ Q a i j w

theorem PackedCheck.toWord {b : Fin 11} {c : ℕ} {V : Summary → ℕ → ℚ} {Q : ℕ → Scalar}
    (h : PackedCheck n u b c V Q) (hu : Width u) :
    WordCheck (n:=n) u b c (fun g => V (summary b.val g)) Q := by
  constructor
  · intro i j g w t
    exact (shortPaid hu b t.reach c i _).trans (h.last i j w _ (FitsSummary.ofDesc t))
  intro a ha i j g w t
  exact (longPaid hu (ha.trans b.isLt) t.reach w i j _).trans
    (h.next a ha i j w _ (FitsSummary.ofDesc t))
#print axioms PackedCheck.toWord
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
