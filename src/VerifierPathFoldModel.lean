import VerifierParentLoop

/-! A pure evaluator for the repeating path reader. All four address
inputs are raw register words. The current node has exactly 128 bits. -/
namespace Alias29.U2752.Verifier.PathFold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Wire (pathMod)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {k : Fin 4}
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open Keygen.RootPackets (Pair)
open Alias29.Images.Startup (nodeLo0 nodeLo1)

def valid (sig : Wire.Sig2752 k) (i : Fin 36) (x : BitVec 128) :=
  Sibling.Good (pathMod k i) (sig.path i).val x.toNat

instance (sig : Wire.Sig2752 k) (i : Fin 36) (x : BitVec 128) : Decidable (valid sig i x) := by
  unfold valid Sibling.Good
  infer_instance

def children (sig : Wire.Sig2752 k) (i : Fin 36) (dir : Word) (x : BitVec 128) : Pair :=
  Last.ordered dir x (BitVec.ofNat 128 (recover (pathMod k i) (sig.path i).val x.toNat))

/-- Word 0 contains the already shifted kind and layer, the next index,
and the current height. Word 1 is the tree identifier. -/
def words (kind tree dir height : Word) (p : Pair) : ℕ → Word
  | 0 => (kind ||| ((dir >>> 1) <<< 16)) ||| (height <<< 28)
  | 1 => tree
  | 2 => nodeLo0 p.1
  | 3 => nodeLo1 p.1
  | 4 => nodeLo0 p.2
  | 5 => nodeLo1 p.2
  | _ => 0

def query (sig : Wire.Sig2752 k) (kind tree : Word) (i : Fin 36)
    (dir height : Word) (x : BitVec 128) :=
  mkQuery 1 le_rfl (words kind tree dir height (children sig i dir x))

structure Report where
  node : Option (BitVec 128)
  steps : ℕ
  ordinary : ℕ
  blocks : ℕ

def edgeSteps (m : ℕ) (dir : Word) := Sibling.count m + Order.cost dir + 38
def edgeCost (m : ℕ) (dir : Word) := Sibling.cycles m + Order.cost dir + 40

def Report.prepend (r : Report) (m : ℕ) (dir : Word) : Report :=
  ⟨r.node, edgeSteps m dir + r.steps, edgeCost m dir + r.ordinary, 1 + r.blocks⟩

def rejected : Report := ⟨none, 46, 91, 0⟩

/-- A bad low part stops before querying the parent. This evaluator
counts the failing reader and the rejecting ECALL. -/
def eval (h : Hash) (sig : Wire.Sig2752 k) (kind tree : Word) :
    ℕ → Fin 36 → Word → Word → BitVec 128 → Report
  | 0, _, _, _, x => ⟨some x, 0, 0, 0⟩
  | n+1, i, dir, height, x =>
    if valid sig i x then
      let y := PathMerge.parent (h (query sig kind tree i dir height x))
      (eval h sig kind tree n (i+1) (dir >>> 1) (height+1) y).prepend (pathMod k i) dir
    else rejected

def instructions (k : Fin 4) (i : Fin 36) (dir : Word) : ℕ → ℕ
  | 0 => 0
  | n+1 => edgeSteps (pathMod k i) dir + instructions k (i+1) (dir >>> 1) n

theorem instructions_le (k : Fin 4) (i : Fin 36) (dir : Word) (n : ℕ) :
    instructions k i dir n ≤ 93*n := by
  induction n generalizing i dir with
  | zero => simp [instructions]
  | succ n ih =>
    rw [instructions, Nat.mul_succ, Nat.add_comm _ 93]
    apply Nat.add_le_add _ (ih _ _)
    unfold edgeSteps Sibling.count Order.cost
    split_ifs <;> decide

/-- The existing direction-dependent budget is attained on success.
A rejection stops strictly before all n HASH calls have been issued. -/
structure Bound (k : Fin 4) (i : Fin 36) (dir : Word) (n : ℕ) (r : Report) : Prop where
  steps : r.steps ≤ instructions k i dir n
  ordinary : r.ordinary ≤ Parent.budget k i dir n
  blocks : r.blocks ≤ n
  pass : r.node ≠ none → r.steps = instructions k i dir n ∧
    r.ordinary = Parent.budget k i dir n ∧ r.blocks = n
  fail : r.node = none → r.blocks < n

theorem bound (h : Hash) (sig : Wire.Sig2752 k) (kind tree : Word) (n : ℕ)
    (i : Fin 36) (dir height : Word) (x : BitVec 128) :
    Bound k i dir n (eval h sig kind tree n i dir height x) := by
  induction n generalizing i dir height x with
  | zero => exact ⟨le_rfl, le_rfl, le_rfl, fun _ => ⟨rfl, rfl, rfl⟩, by simp [eval]⟩
  | succ n ih =>
    rw [eval]
    split
    · have tail := ih (i+1) (dir >>> 1) (height+1)
        (PathMerge.parent (h (query sig kind tree i dir height x)))
      refine ⟨Nat.add_le_add_left tail.steps _, Nat.add_le_add_left tail.ordinary _,
        ?_, ?_, ?_⟩
      · exact (Nat.add_le_add_left tail.blocks 1).trans_eq (Nat.add_comm 1 n)
      · intro ok
        obtain ⟨a, b, c⟩ := tail.pass ok
        exact ⟨congrArg (_ + ·) a, congrArg (_ + ·) b,
          (congrArg (1 + ·) c).trans (Nat.add_comm 1 n)⟩
      · intro bad
        exact (Nat.add_lt_add_left (tail.fail bad) 1).trans_eq (Nat.add_comm 1 n)
    · rename_i bad
      have split : pathMod k i &&& (pathMod k i - 1) ≠ 0 := fun e => bad (.inl e)
      refine ⟨?_, ?_, Nat.zero_le _, fun f => False.elim (f rfl), fun _ => Nat.zero_lt_succ _⟩
      · rw [instructions, edgeSteps, Sibling.count, if_neg split]
        exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      · rw [Parent.budget, Sibling.cycles, if_neg split]
        exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

end Alias29.U2752.Verifier.PathFold
