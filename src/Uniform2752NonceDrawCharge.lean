import Uniform2752NoncePaidInputs
import Uniform2752NonceDraw

/-! The population slot bound on the installed grid. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {K V M : Type} (w : Trial K)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open _root_.Alias29.Contest (extend)
variable {Ω : Type} {N : ℕ} {D : Finset Query}
    (B : Draw Ω K V N D) (ω : {o // B.usable o}) (i j : Half)
set_option exponentiation.threshold 2000
variable {T : P → Type} {C : Type}
    (π : ∀ p, Ω × Half × Half → T p) (issue : P → Ω × Half × Half → Prop)

def drawStars (o : Ω) (_i _j : Half) : ℚ :=
  if u : B.usable o then
    starCount (gridServiceP B.layer B.suffix ⟨o,u⟩) (B.tree ⟨o,u⟩) (B.labels ⟨o,u⟩) True N
  else 0

def drawMids (o : Ω) (r s : Half) : ℚ :=
  if u : B.usable o then
    middleCount (gridServiceP B.layer B.suffix ⟨o,u⟩) (B.tree ⟨o,u⟩) (B.labels ⟨o,u⟩)
      (B.gate ⟨o,u⟩ r s).M (B.gate ⟨o,u⟩ r s).hid True N
  else 0

structure CopyData (C : Type) (z : Ω × Half × Half) where
  trial : Trial K
  visits : ∀ p : Marks π issue z, VisitWitness trial D C p.val
  gates : ∀ p, QuarterGate (visits p) V
  grid : ∀ u : B.usable z.1, OnDraw trial B ⟨z.1,u⟩ z.2.1 z.2.2
  loc : Query → P
  prior : ∀ u : B.usable z.1, PriorData trial Subtype.val visits
    (B.gate ⟨z.1,u⟩ z.2.1 z.2.2).M (B.gate ⟨z.1,u⟩ z.2.1 z.2.2).hid loc

theorem drawCharge [Fintype Ω] (copies : ∀ z, CopyData B π issue C z)
    (ε : ℚ) (size : (Fintype.card {o // ¬ B.usable o} : ℚ) = ε * Fintype.card Ω) :
    119808 * (∑ o, ∑ r, ∑ s, places π (marked π issue) o r s) ≤
      (∑ o, ∑ r, ∑ s, drawStars B o r s) + 119808 * (∑ o, ∑ r, ∑ s, drawMids B o r s) +
      3115008 * 2^40 * ε * ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) := by
  have eq : (Fintype.card Half : ℚ) = 2^128 := by rw [Fintype.card_fin]; norm_cast
  have charge := grid_slots π (marked π issue) B.usable ε (drawStars B) (drawMids B) size
  rw [eq] at charge
  apply charge
  · intro o r s u
    let a := copies (o,r,s)
    have grid := a.grid u
    have bound := paidBound a.trial Subtype.val a.visits a.gates Subtype.val_injective
      (a.prior u) (drawCoupled a.trial B ⟨o,u⟩ r s grid)
    rw [grid.service,grid.tree,grid.labels,grid.size] at bound
    rw [places_card,drawStars,dif_pos u,drawMids,dif_pos u]
    exact bound
  · intro o r s u
    let a := copies (o,r,s)
    rw [places_card,drawStars,dif_neg u,drawMids,dif_neg u]
    exact ⟨offBound (publicLaunch Subtype.val a.visits a.gates Subtype.val_injective).real,
      le_rfl,le_rfl⟩

#print axioms drawCharge
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
