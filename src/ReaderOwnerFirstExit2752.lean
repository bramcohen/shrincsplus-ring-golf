import ReaderOwnerStart2752

/-! R3o isolated first owner exit. See ReaderOwnerClear2752.md and R3oOwner2752.md. -/
noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Alias29.SignRetry (exhausted)
open Alias29.U2752 (legacy2752)
open Alias29.U2752.LogCap.OwnerPass (FirstOne)
open Alias29.U2752.Signer.Scan.Attached.Route (height)
open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (Starts starts zeroInputs)
open Uniform2752.CountScreen (data newCT)
open Uniform2752.Digest (Place)
open Uniform2752.Reuse.Mask (layoutDeep upperHiLeaf OwnerFacts unitPolicy)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

/-- The R1 permutation can depend on the exterior of the row.
The carry is fixed by the upper field. -/
structure OwnerR1 (D : Finset Query) where
  carry : Place → (D → Ans) → Fin (newCT 0)
  high : ∀ p (x y : D → Ans), (∀ d ∈ upperHiLeaf (layoutDeep D), x d = y d) →
    carry p x = carry p y
  rho : ∀ p, (D → Ans) → Equiv.Perm (J D p)
  exterior : ∀ p (x y : D → Ans), (∀ d ∈ (layoutDeep D).leaf.F p,
    (∀ j, (layoutDeep D).leaf.block p j ≠ d) → x d = y d) → rho p x = rho p y

namespace OwnerR1
variable {D : Finset Query} (R : OwnerR1 D) (input : ShrincsGolf.Input legacy2752.sizes .sign)

def basis : Basis D where
  carry := R.carry
  start := (starts input).start
  rho := R.rho
  high := R.high
  exterior := R.exterior

def row := (R.basis input).isolated.row

def facts (one : ∀ q : Query, q.1 = 0 → q ∈ D) (p : Place) (x : D → Ans) : OwnerFacts (R.row input) p x := by
  let B := R.basis input
  let hdr := header (p := p) (i := 0) (fun _ => one _ rfl)
  let sp := drawSplit (B.draws hdr x)
  let e := B.cells hdr one x
  have width : (height p).count = 16 ∨ (height p).count = 32 ∨ (height p).count = 64 := by
    cases height p <;> decide
  apply B.isolated.facts p x sp width ((OwnerLayer.fixedPorts zeroInputs (height p)).trans e)
  refine fun v good ok => ?_
  let f := B.read p (((layoutDeep D).leaf.place p).install x v)
  have read : ReadsAtoms p f ((sp.equiv v).1 ∘ e) := B.atom_read hdr one x v
  have ready := (starts input).ready (R.carry p x) (e := e) (z := (sp.equiv v).1)
    (f := f) (p := p) read good ok
  dsimp only [f] at ready
  rw [B.draw_response hdr x v] at ready
  exact ready

theorem firstExit (one : ∀ q : Query, q.1 = 0 → q ∈ D) (p : Place) (x : D → Ans) (v : J D p → Ans) :
    let F := R.facts input one p x
    ∀ h : ¬ F.short (F.sp.equiv v).1,
      exhausted (unitPolicy 0 F.carry).step (data 0).offers 14 ()
        (fun t => BitVec.ofFin ((F.sp.equiv v).2 (F.pairs _ h t))) = false →
      FirstOne ((R.basis input).read p (((layoutDeep D).leaf.place p).install x v))
        ((starts input).start p (R.carry p x)) := by
  intro F h run
  exact (F.issue v h run).2

#print axioms basis
#print axioms row
#print axioms facts
#print axioms firstExit
end OwnerR1
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
end
