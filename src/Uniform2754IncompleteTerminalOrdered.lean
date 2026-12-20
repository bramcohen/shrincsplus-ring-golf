import Uniform2754IncompleteTerminalInitial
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
namespace Terminal
open _root_.Uniform2754.IncompleteWord (live)
open _root_.Uniform2754.IncompleteEndFold (endDist orderings)
variable {X Y : Type}

def Tagged (X Y : Type) : ℕ → Type
  | 0 => Y
  | n+1 => Σ _ : Bool, X × Tagged X Y n

def appendNew (A : FamilyOf Y) (D : Bool → Outcomes X) :
    (n : ℕ) → FamilyOf (Tagged X Y n)
  | 0 => A
  | n+1 => (appendNew A D n).tagged D

theorem appendEq (D : Outcomes X) (p : ℕ → ℚ≥0) (law : D.law = live p 0)
    (fee : ℚ≥0) (k : ℕ) (P : Bool → Outcomes Y) (n : ℕ) :
    (appendNew (incoming D fee k) P n).mass =
      _root_.Uniform2754.IncompleteEndFold.ordered p fee (P false).law (P true).law k n := by
  induction n with
  | zero =>
    funext M I R
    exact incomingEq D p law fee k M I R
  | succ n ih =>
    change ((appendNew (incoming D fee k) P n).tagged P).mass = _
    rw [FamilyOf.step,ih,_root_.Uniform2754.IncompleteEndFold.ordered]

theorem orderedMass (D : Outcomes X) (p : ℕ → ℚ≥0) (law : D.law = live p 0)
    (fee : ℚ≥0) (k : ℕ) (P : Bool → Outcomes Y) (n M I R : ℕ) :
    (appendNew (incoming D fee k) P n).mass M I R =
      (n.factorial : ℚ≥0) * endDist p fee (P false).law (P true).law k n M I R := by
  rw [appendEq D p law,orderings]

#print axioms orderedMass
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
