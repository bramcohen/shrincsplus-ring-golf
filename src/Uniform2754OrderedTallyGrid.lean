import Uniform2754OrderedGroupCost
import Uniform2754OrderedFullPage
import Uniform2754ChainOrderedProofNativeTally
import Uniform2754OrderedEffective
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 17000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Packed

def CoversCell (n : ℕ) (k : Fin 3) (p : Fin 44) (m : ℕ) (w : Window) (Y : Pay) : Prop :=
  ∀ mask a h (y : Fin n → Census.Group),
    Counts w (Single.projectedWindow w n a h mask) y →
    Census.adjustedCost k p m w.tx (univ.val.map y) ≤ Y mask a h

variable {n u : ℕ} {k : Fin 3} {p : Fin 44} {m : ℕ} {w : Window}
    {J : Window → TailTable} {D : ℕ}

theorem cellDominates (ok : CoversCell n k p m w (bill (J w) D)) :
    Dominates (n:=n) 8 u w
      (restricted 8 w (Census.effectiveQuote k p m Census.familyCode)) (bill (J w) D) := by
  intro g h f mask l x pos
  unfold restricted
  split
  · rename_i tag
    exact (Census.compare_group k p m tag).trans (ok _ _ _ _ (tally h x pos))
  unfold bill flagged
  positivity

theorem cellPage {N c : ℕ} (hu : Width u) (hn : n ≤ N) (hc : c < 4)
    (ok : CoversCell n k p m w (bill (J w) D))
    (F : ℕ → ℕ → TailTable) (i j : Bool) {g : Fin n → Status}
    (h : Tracks 8 g w) (tag : FullTag 8 g w) :
    Native.last 8 c u (Census.effectiveQuote k p m Census.familyCode) i j g ≤
      decode (Packed.scale u 8 n D) (page 8 n u (library N 8 c) J F).detailed i j w :=
  fullPage (b:=8) hu hn (by decide) hc (cellDominates ok) F i j h tag

#print axioms cellPage
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
