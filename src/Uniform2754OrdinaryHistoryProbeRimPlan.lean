import Uniform2754OrdinaryHistoryProbeRimMask
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

abbrev Label := Bool × (Bool → Bool)
def flags (U : Span) (X : Leaves) : Label :=
  ((wire X).1,fun b => decide (U b=0))
def unpack (p : Label) : Span := fun b => if p.2 b then 0 else 1

theorem reset (U : Span) (X : Leaves) (x y : Site) :
    flagged (unpack (flags U X)) x 0 y ↔ flagged U x 0 y := by
  apply exists_congr
  intro b
  by_cases e : U b=0
  · simp [flags,unpack,e]
  simp [flags,unpack,e,Nat.pos_of_ne_zero e]

theorem primaryFlags (w : Path) (t : ℕ) (U : Span) (X : Leaves) (Q : Finset Probe) :
    pairBill v ranks S w t U Q =
      pairBill v ranks S w t (unpack (flags U X)) Q := by
  apply sum_congr rfl
  intro u hu
  have e := (mem_filter.mp hu).2
  rw [billed,billed,e,Nat.sub_self,reset]

def tags (B : Finset Probe) (t : ℕ) : List Label → Finset Probe
  | [] => B
  | p::L => badge t p.1 ∪ tags B (t+1) L

structure Message where
  program : List Label
  last : Span
  count : ℕ

def compile (w : Path) (X : ℕ → Leaves) : ℕ → ℕ → Span → Message
  | t,0,U => ⟨[],U,0⟩
  | t,n+1,U =>
    let d := compile w X (t+1) n (updateSpan U (w.dir t) (X t))
    ⟨flags U (X t) :: d.program,d.last,d.count + blocked (X t) + lost U (w.dir t) (X t)⟩

theorem tagEq (w : Path) (X : ℕ → Leaves) (B : Finset Probe)
    (t n : ℕ) (U : Span) :
    tags B t (compile w X t n U).program = mask B (fun i => (wire (X i)).1) t n := by
  induction n generalizing t U with
  | zero => rfl
  | succ n ih => simp only [compile,tags,mask,ih,flags]
#print axioms tagEq
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
