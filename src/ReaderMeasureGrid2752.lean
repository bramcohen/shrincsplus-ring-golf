import ReaderMeasureSchedule2752

/-! A common exterior with all column completions, ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Alias29.Shortage
open Alias29.U2752.SignerLog (sub)
open Alias29.U2752.Coupled (dest fillFree)
open Uniform2754.Compiler (Raw)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.ReaderService (Desk SitePlan Lookup)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (Data)
open Short2755.Primary.RootGame.Alias29.External.Projection (DigTab)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 550

structure Common (d : Draw) (V : Type) where
  aux : d.I → Column → Draw
  data : d.I → Data sub.sizes V
  plan : d.I → SitePlan sub.sizes
  options : d.I → DigTab
  opening : d.I → Message → Lookup
  genuine : (a : d.I) → (j : Column) → (aux a j).I → Query → Ans
  tree : d.I → Raw sub.sizes Bool

namespace Common
variable {d : Draw} {V : Type} (m : Common d V) (n : ℕ)

def book : Book d V where
  aux := m.aux
  site a j l := ⟨m.data a,m.plan a,m.options a,m.opening a,m.genuine a j l⟩

abbrev Completion (a : d.I) (j : Column) :=
  Σ l : (m.aux a j).I, Words (m.book.space.cells ⟨a,j,l⟩)

abbrev Grid := Σ a : d.I, Tape n × (∀ j, m.Completion a j)

def visit (ω : m.Grid n) (j : Column) : m.book.space.Leaf n :=
  ⟨⟨ω.1,j,(ω.2.2 j).1⟩,(ω.2.2 j).2,ω.2.1⟩

def layer (ω : m.Grid n) :=
  (m.data ω.1).layer (m.plan ω.1) (m.options ω.1) (m.opening ω.1)

def gates (ω : m.Grid n) (a s : Fin (2^128)) :=
  m.book.gate n (m.visit n ω (a,s))

theorem hΔ (ω : m.Grid n) (a s : Fin (2^128)) :
    (m.gates n ω a s).Δ = m.layer n ω := rfl

theorem hk (ω : m.Grid n) (a s : Fin (2^128)) :
    (m.gates n ω a s).sk = key a s := rfl

theorem destination (ω : m.Grid n) (a s : Fin (2^128)) :
    let b := m.visit n ω (a,s)
    gridDestP (m.layer n) (fun z => z.2.1) (fun z => m.tree z.1) (fun _ => Desk.labels)
      (m.gates n) ω a s =
      fillFree (m.book.outside b.1) (dest (m.book.schedule n m.tree b.1) b.2.1 b.2.2) :=
  m.book.grid_fill n m.tree (m.layer n) (fun z => z.2.1) (fun z => m.tree z.1)
    (m.gates n) (m.visit n ω (a,s)) ω rfl rfl rfl rfl

#print axioms hΔ
#print axioms hk
#print axioms destination
end Common
end
end Uniform2752.Reader.Prep.Measure
