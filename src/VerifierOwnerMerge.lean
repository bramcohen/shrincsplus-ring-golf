import VerifierPathBounds
import VerifierUnaryReply

/-! The owner uses a masked sibling at every depth, including the
handoff. Its edge function depends only on the wire record, current
node, address and fixed HASH function. -/
namespace Alias29.U2752.Verifier.LoadedPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Keygen.RootPackets (Pair)
open Wire (pathMod)
open PathBudget (repeats)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

theorem length : ∀ k : Fin 4,
    repeats k 0 = 3 + k.val % 2 + k.val / 2 ∧ repeats k 0 ≤ 5 := by decide +kernel

theorem masks : ∀ (k : Fin 4) (i : Fin 36), i.val ≤ repeats k 0 →
    pathMod k i &&& (pathMod k i - 1) = 0 := by decide +kernel

variable {k : Fin 4}

def children (sig : Wire.Sig2752 k) (i : Fin 36) (dir : Word) (x : BitVec 128) : Pair :=
  Last.ordered dir x (BitVec.ofNat 128 (recover (pathMod k i) (sig.path i).val x.toNat))

def query (sig : Wire.Sig2752 k) (i : Fin 36) (dir : Word) (tree : ℕ) (x : BitVec 128) : Query :=
  let p := children sig i dir x
  (PathMerge.circuit 6 0 tree (dir.toNat / 2) i.val 0
    (p.1.setWidth 129) (p.2.setWidth 129)).query

def jump (dir : Word) := if dir.toNat % 2 = 0 then 0 else 1

theorem cost (dir : Word) : Order.cost dir = 8 + jump dir := by
  unfold Order.cost jump
  split <;> rfl

structure NodeAt (s : MachineState) (i : Fin 36) (dir : Word) (tree : ℕ) (x : BitVec 128) : Prop where
  node : Sibling.current s = x.toNat
  index : s.getReg .x22 = dir
  small : dir.toNat < 64
  kind : s.getReg .x26 = 1536
  position : (s.getReg .x27).toNat = tree
  height : (s.getReg .x28).toNat = i.val

variable {s t : MachineState} {i : Fin 36} {dir : Word} {tree n : ℕ} {x : BitVec 128}
  {sig : Wire.Sig2752 k}

theorem pair_eq (sig : Wire.Sig2752 k) (i : Fin 36)
    (index : s.getReg .x22 = dir) (node : Sibling.current s = x.toNat) :
    Order.pair s (pathMod k i) (sig.path i).val = children sig i dir x := by
  rw [Order.pair, node, index, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem NodeAt.next (a : NodeAt s i dir tree x) {v : BitVec 256} (d : Parent.Done s t v)
    (bound : i.val ≤ 5) :
    NodeAt t (i+1) (dir >>> 1) tree (PathMerge.parent v) := by
  have small := a.small
  refine ⟨d.current, by rw [d.index, a.index], ?_, (d.regs _ (by decide)).trans a.kind,
    by rw [d.regs .x27 (by decide), a.position], ?_⟩
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  · rw [d.height, BitVec.toNat_add, a.height, show (1 : Word).toNat = 1 by rfl,
      Fin.val_add, show (1 : Fin 36).val = 1 by rfl]
    omega

/-- The ECALL is the reference kind-6 merge at the current slot.
Each odd direction incurs one extra instruction and one extra cycle. -/
theorem merge (h : Hash) (a : NodeAt s i dir tree x) (r : Parent.Ready s sig i (n+1))
    (slot : i.val ≤ repeats k 0) :
    ∃ t, Parent.Done s t (h (query sig i dir tree x)) ∧
      Unary.Run h s t (61 + jump dir) (72 + jump dir) 1 := by
  have mask := masks k i slot
  obtain ⟨u, step, call, _⟩ := Parent.packet r.site r.entry (.inl mask)
  have height := (length k).2
  have tag : (s.getReg .x26).toNat = (6 : Fin 16).val * 2^8 + (0 : Fin 16).val * 2^12 := by
    rw [a.kind]
    rfl
  have index : (s.getReg .x22).toNat / 2 < 4096 := by
    rw [a.index]
    have := a.small
    omega
  have eq : hashInput u = query sig i dir tree x := by
    have packet := call.circuit 6 0 tag index (by rw [a.height]; omega)
    rw [a.position, a.index, a.height, pair_eq sig i a.index a.node] at packet
    exact packet
  have ask := Unary.Run.hash h call.op call.mode call.valid (by rw [call.input]; rfl)
  rw [eq] at ask
  obtain ⟨t, reply, done⟩ := Parent.resume r.site call (h (query sig i dir tree x))
  have run := ((Unary.Run.steps h step).trans ask).trans (Unary.Run.steps h reply)
  rw [Order.count, Order.cycles, Sibling.count, Sibling.cycles, if_pos mask, if_pos mask,
    a.index, cost] at run
  rw [show 15+(8+jump dir)+23+1+14 = 61+jump dir by omega,
    show 24+(8+jump dir)+23+0+17 = 72+jump dir by omega] at run
  exact ⟨t,done,run⟩

end Alias29.U2752.Verifier.LoadedPath
