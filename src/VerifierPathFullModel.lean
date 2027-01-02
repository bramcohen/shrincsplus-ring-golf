import VerifierTreeHead2752
import VerifierPathFold2752
import VerifierPathLast2752

/-! Pure references from a tree's leaf pair through its next draw or
the terminal key comparison. A missing result means an early rejection.
A computed key may still differ from the supplied key. -/
namespace Alias29.U2752.Verifier.PathFull
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.Startup (Node)
open Keygen.RootPackets (Pair)
open Uniform2752.Digest (Token)
open PathBudget (leafIndex treeKind shallow repeats start treeOrdinary treeBlocks)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {k l : Fin 4} {i : Fin 3} {sig : Wire.Sig2752 k}
  {lf tree : Word} {x y : Node} {m : Token} {pk : PublicKey}

structure Report (α : Type) where
  value : Option α
  steps : ℕ
  ordinary : ℕ
  blocks : ℕ

namespace Report
variable {α β : Type} {r : Report α}

def cycles (r : Report α) := r.ordinary + 130 * r.blocks

def prepend (r : Report α) (t : Report β) : Report β :=
  ⟨t.value, r.steps + t.steps, r.ordinary + t.ordinary, r.blocks + t.blocks⟩

def finish (r : Report α) (f : α → Report β) : Report β :=
  match r.value with
  | none => ⟨none, r.steps, r.ordinary, r.blocks⟩
  | some z => r.prepend (f z)

theorem stop (bad : r.value = none) (f : α → Report β) :
    r.finish f = ⟨none, r.steps, r.ordinary, r.blocks⟩ := by rw [finish, bad]

theorem next {z : α} (ok : r.value = some z) (f : α → Report β) :
    r.finish f = r.prepend (f z) := by rw [finish, ok]

theorem finish_iff (r : Report α) (f : α → Report β) (b : β) :
    (r.finish f).value = some b ↔ ∃ a, r.value = some a ∧ (f a).value = some b := by
  cases e : r.value with
  | none => rw [stop e]; simp
  | some z => rw [next e]; simp [prepend]

end Report

/-- The first edge has its own sibling. Only subsequent edges
consume records starting at the group's first slot. -/
def climb (h : Hash) (sig : Wire.Sig2752 k) (l : Fin 4)
    (lf tree : Word) (x y : Node) : Report Node :=
  let r := PathFold.layer h sig l (treeKind l) tree (leafIndex l lf >>> (1 : ℕ))
    (BitVec.ofNat 64 (shallow k l + 1)) (TreeHead.result h k l lf tree x y)
  ⟨r.node, TreeHead.instructions k l lf + r.steps, TreeHead.ordinary k l lf + r.ordinary,
    1 + r.blocks⟩

def direction (k l : Fin 4) (lf : Word) : Word :=
  (leafIndex l lf >>> (1 : ℕ)) >>> repeats k l.succ

def handoff (sig : Wire.Sig2752 k) (i : Fin 3) (dir : Word) (z : Node) : Report Pair :=
  if PathLast.low sig i z < 2^120 then
    ⟨some (PathLast.children sig i z dir), 60 + dir.toNat % 2, 105 + dir.toNat % 2, 0⟩
  else ⟨none, 48, 93, 0⟩

def lower (h : Hash) (sig : Wire.Sig2752 k) (i : Fin 3)
    (lf tree : Word) (x y : Node) : Report Pair :=
  (climb h sig i.castSucc lf tree x y).finish (handoff sig i (direction k i.castSucc lf))

def compareKey (h : Hash) (sig : Wire.Sig2752 k) (m : Token) (pk : PublicKey)
    (dir : Word) (z : Node) : Report PublicKey :=
  if Last.candidate sig.top m z pk < 131 * 2^120 then
    ⟨some (PathLast.calculated h sig m z pk dir), 146 + dir.toNat % 2, 200 + dir.toNat % 2, 3⟩
  else ⟨none, 59, 92, 0⟩

def top (h : Hash) (sig : Wire.Sig2752 k) (lf tree : Word) (x y : Node)
    (m : Token) (pk : PublicKey) : Report PublicKey :=
  (climb h sig 3 lf tree x y).finish (compareKey h sig m pk (direction k 3 lf))

theorem compare_iff (h : Hash) (sig : Wire.Sig2752 k) (m : Token) (pk : PublicKey)
    (dir : Word) (z : Node) :
    (compareKey h sig m pk dir z).value = some pk ↔
      Last.candidate sig.top m z pk < 131 * 2^120 ∧ PathLast.calculated h sig m z pk dir = pk := by
  unfold compareKey
  split <;> simp_all

/-- Acceptance needs a successful climb, an in-range top candidate,
and equality of the key computed on the final ordered children. -/
theorem accepts_iff (h : Hash) (sig : Wire.Sig2752 k) (lf tree : Word) (x y : Node)
    (m : Token) (pk : PublicKey) :
    (top h sig lf tree x y m pk).value = some pk ↔
      ∃ z, (climb h sig 3 lf tree x y).value = some z ∧
        Last.candidate sig.top m z pk < 131 * 2^120 ∧
        PathLast.calculated h sig m z pk (direction k 3 lf) = pk := by
  simp only [top, Report.finish_iff, compare_iff]

end Alias29.U2752.Verifier.PathFull
