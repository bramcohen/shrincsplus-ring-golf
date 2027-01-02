import VerifierPathBudget2752
import HypertreeLeafAnswer

/-! The first parent of a tree uses a separate sibling, the leaf's
layer and tree, kind 2 and step zero. Its address skips half the
deep positions when the control row selects a short path. -/
namespace Alias29.U2752.Verifier.TreeHead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open PathBudget (Tree Prepared First AtReader leafIndex treeKind shallow setupCost)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open Keygen.RootPackets (Pair)
open PathBudget (cutoff parameters)

theorem index_eq (l : Fin 4) (lf : Word) :
    (leafIndex l lf).toNat = LeafAnswer.index l lf.toNat := by
  have eq := (parameters l).1
  have small := (parameters l).2.2.1
  have half : (BitVec.ofNat 64 (cutoff l) >>> (1 : Nat)).toNat = Cycles.deep l.val := by
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow]
    omega
  unfold leafIndex LeafAnswer.index
  dsimp only
  split
  · rw [if_neg (by omega)]
  · have le : (BitVec.ofNat 64 (cutoff l) >>> (1 : Nat)) ≤ lf := by
      rw [BitVec.le_def]
      omega
    rw [if_pos (by omega),BitVec.toNat_sub_of_le le,half]
    omega

theorem index_le (l : Fin 4) (lf : Word) : (leafIndex l lf).toNat ≤ lf.toNat := by
  rw [index_eq,LeafAnswer.index]
  split <;> omega

theorem index_parity (l : Fin 4) (lf : Word) :
    (leafIndex l lf).toNat % 2 = lf.toNat % 2 := by
  rw [index_eq,LeafAnswer.parity]

theorem kind_eq : ∀ l : Fin 4,
    (treeKind l).toNat = 2 * 2^8 + l.val * 2^12 := by decide +kernel

structure Inputs (s : MachineState) (lf tree : Word) (x y : BitVec 128) : Prop where
  leaf : s.getReg .x26 = lf
  position : s.getReg .x27 = tree
  node : Sibling.current s = x.toNat
  sibling : Last.wide (s.getMem 4416) (s.getMem 4424) = y.toNat
  small : lf.toNat < 4096

def children (l : Fin 4) (lf : Word) (x y : BitVec 128) : Pair :=
  Last.ordered (leafIndex l lf) x y

def query (k l : Fin 4) (lf tree : Word) (x y : BitVec 128) : Query :=
  let p := children l lf x y
  (PathMerge.circuit 2 l.val tree.toNat ((leafIndex l lf).toNat / 2) (shallow k l) 0
    (p.1.setWidth 129) (p.2.setWidth 129)).query

def result (h : Hash) (k l : Fin 4) (lf tree : Word) (x y : BitVec 128) :=
  PathMerge.parent (h (query k l lf tree x y))

variable {s u : MachineState} {k l : Fin 4} {lf tree : Word} {x y : BitVec 128}

theorem Inputs.of_words (leaf : s.getReg .x26 = lf) (pos : s.getReg .x27 = tree)
    (node : s.getReg .x21 ++ s.getReg .x20 = x)
    (sib : s.getMem 4424 ++ s.getMem 4416 = y) (small : lf.toNat < 4096) :
    Inputs s lf tree x y := by
  have join (a b : Word) : Last.wide a b = (b ++ a).toNat := by
    rw [BitVec.toNat_append,Nat.or_comm,nat_lor_eq_add_of_shift a.isLt,Nat.mul_comm]
    rfl
  rw [← node,← sib]
  exact ⟨leaf,pos,join _ _,join _ _,small⟩

theorem Inputs.pair (a : Inputs s lf tree x y) (p : Prepared s u k l) :
    Order.children u = children l lf x y := by
  rw [Order.children,p.index,a.leaf,p.node,p.sibling,a.node,a.sibling,
    BitVec.ofNat_toNat,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.setWidth_eq]
  rfl

theorem Inputs.packet (a : Inputs s lf tree x y) (p : Prepared s u k l) :
    mkQuery 1 le_rfl (Order.words u (Order.children u)) = query k l lf tree x y := by
  let layer : Fin 16 := ⟨l.val,by omega⟩
  have tag : (u.getReg .x26).toNat = (2 : Fin 16).val * 2^8 + layer.val * 2^12 := by
    rw [p.kind,kind_eq]
    rfl
  have idx : (u.getReg .x22).toNat / 2 < 4096 := by
    rw [p.index,a.leaf]
    have := (index_le l lf).trans_lt a.small
    omega
  have level : (u.getReg .x28).toNat < 32 := by
    have := (PathBudget.heights k).2 l
    have := (parameters l).2.2.2
    rw [p.depth]
    omega
  have eq := Order.circuit_words u (Order.children u) 2 layer tag idx level
  rw [p.position,a.position,p.index,a.leaf,p.depth,a.pair p] at eq
  rw [a.pair p]
  exact eq

end Alias29.U2752.Verifier.TreeHead
