import Uniform2754IncompletePrefixReplay
import Uniform2754IncompletePrefixErase
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Forest

private theorem oddScale (i j : ℕ) (x y : ℤ)
    (eq : (2*x-1)*size i = (2*y-1)*size j) : i = j ∧ x = y := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero =>
      change (2*x-1)*1 = (2*y-1)*1 at eq
      omega
    | succ j =>
      rw [size_succ,←mul_assoc,mul_comm (2*y-1) 2,mul_assoc] at eq
      change (2*x-1)*1 = _ at eq
      omega
  | succ i ih =>
    cases j with
    | zero =>
      rw [size_succ,←mul_assoc,mul_comm (2*x-1) 2,mul_assoc] at eq
      change _ = (2*y-1)*1 at eq
      omega
    | succ j =>
      rw [size_succ,size_succ,←mul_assoc,mul_comm (2*x-1) 2,mul_assoc,
        ←mul_assoc (2*y-1),mul_comm (2*y-1) 2,mul_assoc] at eq
      have h := ih j (by omega)
      omega

theorem sameLeft {g : ℤ} {b : ℕ} {x y : Spot} (hx : x ∈ slotsHere g b)
    (hy : y ∈ slotsHere g b) (pos : 0 < (arcs g b).left x)
    (eq : (arcs g b).left x = (arcs g b).left y) : x = y := by
  delta arcs at pos eq
  simp only [Cover.L] at pos eq
  have ax := ((slotsMem x).mp hx).1
  have ay := ((slotsMem y).mp hy).1
  have a := oddScale (b-x.1-1) (b-y.1-1) x.2 y.2 (by omega)
  exact Prod.ext (by omega) a.2

theorem sweepMoves (g : ℤ) (b : ℕ) (d l y : ℤ) :
    moves g b d l y = (slotsHere g b).filter (fun z =>
      y+d < g*size b ∧ l < (arcs g b).left z ∧
        (arcs g b).left z ≤ y+d ∧ y < (arcs g b).right z) := rfl

theorem sweepPeel {g d l y : ℤ} {b : ℕ} {z : Spot} (hl : 0 ≤ l)
    (hz : z ∈ moves g b d l y) (edge : (arcs g b).left z = l+1) :
    moves g b d l y = insert z (moves g b d (l+1) y) := by
  ext x
  rw [mem_insert]
  simp only [sweepMoves,mem_filter] at hz ⊢
  constructor
  · intro h
    by_cases e : (arcs g b).left x = l+1
    · exact Or.inl (sameLeft h.1 hz.1 (by omega) (e.trans edge.symm))
    exact Or.inr ⟨h.1,h.2.1,by omega,h.2.2.2⟩
  rintro (rfl|h)
  · exact hz
  exact ⟨h.1,h.2.1,by omega,h.2.2.2⟩

theorem sweepStep {g d l y : ℤ} {b : ℕ} {z : Spot} (hl : 0 ≤ l)
    (hz : z ∈ moves g b d l y) (edge : (arcs g b).left z = l+1)
    (w : Spot → ℚ) (c r : ℕ) (need : Bool) :
    replay g b d w (c+1) l y need r =
      liftMark (w z) (replay g b d w c (y+d) ((arcs g b).right z)
        (need && decide (z.1+1 ≠ b))) r + replay g b d w (c+1) (l+1) y need r := by
  simp only [replay]
  rw [sweepPeel hl hz edge,sum_insert]
  simp [sweepMoves,edge]

#print axioms sweepStep
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
