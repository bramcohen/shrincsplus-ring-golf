import Uniform2754IncompleteWaveSlipDraw
import Uniform2754IncompleteWaveWitness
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
open Terminal
open _root_.Uniform2754.IncompleteSlots (slotsOf)

namespace Stage
variable (u : Stage n)
def choices (B : ℕ) (pen : ℚ≥0) :=
  (repairs capacity28 B 28 pen u.good u.M u.owners.card).slips u.ownersᶜ

def matched (p : Tapes (Fin n)) (w : Path) (B : ℕ) (z : Slip n) :=
  z.fits (siteTest p w B) ∧ earlier p w B (slotsOf u.M) z.names

theorem free {B : ℕ} {pen : ℚ≥0} {z : Slip n} (h : z ∈ u.choices B pen) :
    z.names ⊆ u.ownersᶜ ∧ z.separate := Scheme.available h
end Stage

theorem slipCover {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n}
    (small : n ≤ 28) (branch : B = 28 ∨ B = 32) (regular : Event.regular k b r) :
    ∃ u : Stage n, u.Valid ∧ modelsAt k r b univ B u.x ∧
      (∀ a ∈ u.owners, (u.x a).2 = physicalMask (B/4) r (b a)) ∧
      ∀ pen, 1 ≤ ∑ z ∈ u.choices B pen,
        if u.matched (Event.tapes k b) (Event.path k r) B z then z.weight else 0 := by
  obtain ⟨u,v,m,mask,h⟩ := physicalWord small branch regular
  refine ⟨u,v,m,mask,?_⟩
  intro pen
  let P := earlier (Event.tapes k b) (Event.path k r) B (slotsOf u.M)
  have cover := h pen (fun X => if P X then 1 else 0)
    (fun X _ hx => by rw [if_pos (show P X from hx)])
  rw [Stage.draw,Scheme.slipDraw] at cover
  refine cover.trans (le_of_eq (sum_congr rfl fun z _ => ?_))
  unfold Stage.matched
  simp only [P]
  split_ifs <;> simp_all

#print axioms slipCover
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
