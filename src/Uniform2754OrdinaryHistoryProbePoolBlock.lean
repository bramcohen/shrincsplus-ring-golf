import Uniform2754OrdinaryHistoryProbePoolFamily
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance blockProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {α : Type}

abbrev SlotDraw := Σ _ : List Bool, Finset Probe
abbrev BlockDraw (α : Type) := Σ _ : SlotDraw, α × Fin 2025

variable (w : List Bool → Path) (t : ℕ) (U : Rim.Span)
    (Z : List Bool → Rim.Span → Family α)

def selections : Finset SlotDraw :=
  (Tree.words 4).sigma fun ys => (stack (w ys) t 4).powerset

def message (s : SlotDraw) := Rim.compile (w s.1) (Rim.decode s.2) t 4 U
def shape (s : SlotDraw) := labeled (w s.1) t (message w t U s).program
def child (s : SlotDraw) := Z s.1 (message w t U s).last

def blockFamily (A : ℕ) : Family (BlockDraw α) where
  domain := (selections w t).sigma fun s => (child w t U Z s).domain ×ˢ univ
  weight z := (-1:ℚ)^z.1.2.card * (child w t U Z z.1).weight z.2.1 / 32400
  center z := affine (shape w t U z.1) (digitsLast z.2.2.val) ((child w t U Z z.1).center z.2.1)
  active z := ((A:ℚ)-(message w t U z.1).count)/256+(child w t U Z z.1).active z.2.1 +
    primary (shape w t U z.1) (digitsLast z.2.2.val) ((child w t U Z z.1).center z.2.1)/256

theorem unroll (A c h : ℕ) :
    (blockFamily w t U Z A).power c h =
      ∑ ys ∈ Tree.words 4,∑ D ∈ (stack (w ys) t 4).powerset,
      ∑ a ∈ (child w t U Z ⟨ys,D⟩).domain,∑ i : Fin 2025,
        let z : BlockDraw α := ⟨⟨ys,D⟩,a,i⟩
        (blockFamily w t U Z A).weight z *
        ((blockFamily w t U Z A).center z^c*(blockFamily w t U Z A).active z^h) := by
  unfold Family.power
  simp only [blockFamily,selections,Finset.sum_sigma,Finset.sum_product]

#print axioms unroll
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
