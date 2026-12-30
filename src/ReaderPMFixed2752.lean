import Uniform2752ReaderPhysicalFill

/-! ReaderPM2752. Placement on the full free cube and after exchange. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame DigTab)
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.ReaderService
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000
attribute [local irreducible] frame
open Alias29.U2752.Coupled (Cells fillFree)
open Alias29.U2752.Coupled (Adaptive destFull exchange_fill exchange_sum)
open Finset

theorem fixed_of_place {sz : Sizes} {K : Type} {m : ℕ}
    {f : Fin m → Family sz K} {Δ : Deep sz K} {bg T : Query → BitVec 256}
    {sk : SecretKey} (ok : Place f Δ bg sk T) : placeT f Δ bg sk T = T := by
  funext q
  unfold placeT
  cases hd : deepAt Δ q with
  | some c =>
    split
    · next h => exact (ok.1 q c hd h.1 h.2).symm
    · rfl
  | none =>
    cases hg : gateAt f q with
    | some s =>
      split
      · next h => exact (ok.2.1 q s hg h).symm
      · rfl
    | none =>
      split
      · rfl
      · next h => exact (ok.2.2 q hd hg h).symm

namespace Data
variable {sz : Sizes} {V : Type} (d : Data sz V) (p : SitePlan sz)
    (H : DigTab) (o : Message → Lookup) (sk : SecretKey) (I : Query → BitVec 256)

abbrev pmTable (w : Cells (d.free p H o sk) → BitVec 256) :=
  fillFree (d.outside p H o sk I) w

theorem pmInstalled (w : Cells (d.free p H o sk) → BitVec 256) :
    d.Installed p H o sk I (d.pmTable p H o sk I w) := by
  have h := (place_fill_iff _ _ _ _ (d.gd p H o) I (d.hI p H o sk I)
    (d.pmTable p H o sk I w)).mpr (by
      intro q hq
      unfold pmTable fillFree
      rw [dif_neg hq]
      <;> rfl)
  exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩

theorem pmFixed (w : Cells (d.free p H o sk) → BitVec 256) :
    placeT (d.fs o) (d.layer p H o) (d.bg p H) sk (d.pmTable p H o sk I w) =
      d.pmTable p H o sk I w := by
  have h := d.pmInstalled p H o sk I w
  exact fixed_of_place ⟨h.deep, h.gates, h.rest⟩

variable {n : ℕ} (S : Adaptive (A := BitVec 256) (d.free p H o sk) n)

theorem pmAfter (w : Cells (d.free p H o sk) → BitVec 256) (u : Fin n → BitVec 256) :
    let T := destFull S (d.pmTable p H o sk I w) u
    d.Installed p H o sk I T ∧ placeT (d.fs o) (d.layer p H o) (d.bg p H) sk T = T := by
  dsimp only [pmTable]
  rw [exchange_fill]
  exact ⟨d.pmInstalled p H o sk I _, d.pmFixed p H o sk I _⟩

theorem pmSum (G : (Query → BitVec 256) → ℚ) :
    (∑ w, ∑ u, G (destFull S (d.pmTable p H o sk I w) u)) =
      ∑ w, ∑ _u : Fin n → BitVec 256, G (d.pmTable p H o sk I w) :=
  exchange_sum S (d.outside p H o sk I) G

#print axioms fixed_of_place
#print axioms pmInstalled
#print axioms pmFixed
#print axioms pmAfter
#print axioms pmSum
end Data
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
