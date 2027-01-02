import VerifierPathFullTop

/-! The exact charges of each tree segment fit its profile-specific
allowances. A successful lower handoff and any completed key
comparison spend all scheduled blocks, even on a key mismatch. -/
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

structure Fits {α : Type} (r : Report α) (n c b : ℕ) : Prop where
  steps : r.steps ≤ n
  ordinary : r.ordinary ≤ c
  blocks : r.blocks ≤ b
  full : r.value ≠ none → r.blocks = b

abbrev Limits {α : Type} (k l : Fin 4) (r : Report α) :=
  Fits r 2500 (treeOrdinary k l) (treeBlocks k l)

private theorem Fits.finish {α β : Type} {r : Report α} {f : α → Report β}
    {n c b m d a : ℕ} (p : Fits r n c b) (q : ∀ z, Fits (f z) m d a) :
    Fits (r.finish f) (n+m) (c+d) (b+a) := by
  cases e : r.value with
  | none =>
    rw [Report.stop e]
    exact ⟨p.steps.trans (Nat.le_add_right _ _), p.ordinary.trans (Nat.le_add_right _ _),
      p.blocks.trans (Nat.le_add_right _ _), fun bad => False.elim (bad rfl)⟩
  | some z =>
    rw [Report.next e]
    exact ⟨Nat.add_le_add p.steps (q z).steps, Nat.add_le_add p.ordinary (q z).ordinary,
      Nat.add_le_add p.blocks (q z).blocks,
      fun ok => congrArg₂ Nat.add (p.full (e ▸ Option.some_ne_none z)) ((q z).full ok)⟩

private def through (k l : Fin 4) :=
  PathBudget.setupCost k l + 48 + PathBudget.bound k (start k l.succ) (repeats k l.succ)

private theorem climb_limits (h : Hash) (sig : Wire.Sig2752 k) (l : Fin 4)
    (lf tree : Word) (x y : Node) :
    Fits (climb h sig l lf tree x y) 804 (through k l) (1 + repeats k l.succ) := by
  let dir := leafIndex l lf >>> (1 : ℕ)
  let ht := BitVec.ofNat 64 (shallow k l + 1)
  let z := TreeHead.result h k l lf tree x y
  have first := TreeHead.costs k l lf
  have loop := PathFold.limits h sig l (treeKind l) tree dir ht z
  have exactCost := PathFold.bound h sig (treeKind l) tree (repeats k l.succ)
    (start k l.succ) dir ht z
  refine ⟨Nat.le_trans (Nat.add_le_add (Nat.le_refl _) loop.1) ?_,
    Nat.add_le_add first.2.2 loop.2.2.2, Nat.add_le_add_left loop.2.2.1 1,
    fun ok => congrArg (1 + ·) (exactCost.pass ok).2.2⟩
  have range : ∀ k l : Fin 4, shallow k l ≤ 1 ∧ repeats k l.succ ≤ 8 := by decide +kernel
  have := range k l
  have jump : TreeHead.jump lf ≤ 1 := by unfold TreeHead.jump; split <;> decide
  omega

private theorem handoff_limits (sig : Wire.Sig2752 k) (i : Fin 3) (dir : Word) (z : Node) :
    Fits (handoff sig i dir z) 61 106 0 := by
  unfold handoff
  split <;> exact ⟨by dsimp; omega, by dsimp; omega, le_rfl, fun _ => rfl⟩

private theorem compare_limits (h : Hash) (sig : Wire.Sig2752 k) (m : Token) (pk : PublicKey)
    (dir : Word) (z : Node) :
    Fits (compareKey h sig m pk dir z) 147 201 3 := by
  unfold compareKey
  split
  · exact ⟨by dsimp; omega, by dsimp; omega, le_rfl, fun _ => rfl⟩
  · exact ⟨by decide, by decide, by decide, fun bad => False.elim (bad rfl)⟩

private theorem schedule : ∀ (k : Fin 4) (i : Fin 3),
    treeOrdinary k i.castSucc = through k i.castSucc + 106 ∧
    treeBlocks k i.castSucc = 1 + repeats k i.castSucc.succ + 0 := by decide +kernel

theorem lower_limits (h : Hash) (sig : Wire.Sig2752 k) (i : Fin 3)
    (lf tree : Word) (x y : Node) : Limits k i.castSucc (lower h sig i lf tree x y) := by
  have b := (climb_limits h sig i.castSucc lf tree x y).finish
    (handoff_limits sig i (direction k i.castSucc lf))
  unfold Limits
  rw [(schedule k i).1, (schedule k i).2]
  exact ⟨b.steps.trans (by decide), b.ordinary, b.blocks, b.full⟩

theorem top_limits (h : Hash) (sig : Wire.Sig2752 k) (lf tree : Word) (x y : Node) (m : Token)
    (pk : PublicKey) : Limits k 3 (top h sig lf tree x y m pk) := by
  have b := (climb_limits h sig 3 lf tree x y).finish (compare_limits h sig m pk (direction k 3 lf))
  have sum : treeOrdinary k 3 = through k 3 + 201 := by
    change PathBudget.setupCost k 3 + 48 + (_ + 201) = _
    rw [← Nat.add_assoc]
    rfl
  unfold Limits
  rw [sum]
  exact ⟨b.steps.trans (by decide), b.ordinary, b.blocks, b.full⟩

theorem cycles_le {α : Type} {r : Report α} (p : Limits k l r) : r.cycles ≤ 2500 := by
  have cap : ∀ k l : Fin 4, treeOrdinary k l + 130 * treeBlocks k l ≤ 2500 := by decide +kernel
  exact (Nat.add_le_add p.ordinary (Nat.mul_le_mul_left _ p.blocks)).trans (cap k l)

end Alias29.U2752.Verifier.PathFull
