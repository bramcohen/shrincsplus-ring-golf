import VerifierTreeHeadPacket
import VerifierUnaryReply

/-! Execute the first kind-2 parent of the verifier tree, including
the deep or short route into its ordered packet. The saved path cursor
is restored but does not advance until the next reader. -/
namespace Alias29.U2752.Verifier.TreeHead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open PathBudget (Tree Prepared First AtReader leafIndex treeKind shallow setupCost)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

def jump (lf : Word) := if lf.toNat % 2 = 0 then 0 else 1
def instructions (k l : Fin 4) (lf : Word) := setupCost k l + 45 + jump lf
def ordinary (k l : Fin 4) (lf : Word) := setupCost k l + 47 + jump lf

theorem costs (k l : Fin 4) (lf : Word) :
    instructions k l lf = 56 + 3 * shallow k l + jump lf ∧
    ordinary k l lf = 58 + 3 * shallow k l + jump lf ∧
    ordinary k l lf ≤ setupCost k l + 48 := by
  unfold instructions ordinary setupCost jump
  split <;> omega

theorem orderCost (l : Fin 4) (lf : Word) :
    Order.cost (leafIndex l lf) = 8 + jump lf := by
  rw [Order.cost,index_parity,jump]
  split <;> rfl

variable {s u v : MachineState} {k l : Fin 4} {sig : Wire.Sig2752 k}
  {lf tree : Word} {x y z : BitVec 128}

structure Done (s v : MachineState) (sig : Wire.Sig2752 k) (l : Fin 4)
    (lf tree : Word) (z : BitVec 128) : Prop extends AtReader s v sig l where
  node : v.getReg .x21 ++ v.getReg .x20 = z
  index : v.getReg .x22 = leafIndex l lf >>> (1 : Nat)
  kind : v.getReg .x26 = treeKind l
  position : v.getReg .x27 = tree
  height : v.getReg .x28 = BitVec.ofNat 64 (shallow k l + 1)
  bound : (v.getReg .x25).toNat = PathBudget.limit l
  small : (v.getReg .x22).toNat < 2048

theorem Done.current (d : Done s v sig l lf tree z) : Sibling.current v = z.toNat := by
  rw [← d.node,BitVec.toNat_append,Nat.or_comm,nat_lor_eq_add_of_shift (v.getReg .x20).isLt,
    Nat.mul_comm]
  rfl

theorem finish (r : Tree s sig l) (a : Inputs s lf tree x y)
    (p : Prepared s u k l) {b : BitVec 256} (f : First u v b) :
    Done s v sig l lf tree (PathMerge.parent b) := by
  have eq := p.index.trans (congrArg (leafIndex l) a.leaf)
  refine ⟨PathBudget.reader_state r p f,f.node,
    f.index.trans (congrArg (fun w : Word => w >>> (1 : Nat)) eq),
    f.kind.trans p.kind,f.position.trans (p.position.trans a.position),?_,?_,?_⟩
  · rw [f.height,BitVec.ofNat_add,← p.depth,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  · rw [f.bound,p.bound]
  · rw [f.index,eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    have := (index_le l lf).trans_lt a.small
    omega

/-- For any fixed HASH function, all the way from PC 11008 to the
first repeating sibling reader at PC 11264. `Unary.Run.execute`
specializes this trace to any remaining instruction budget. -/
theorem run (r : Tree s sig l) (a : Inputs s lf tree x y) (h : Hash) :
    ∃ v, Done s v sig l lf tree (result h k l lf tree x y) ∧
      Unary.Run h s v (instructions k l lf) (ordinary k l lf) 1 := by
  obtain ⟨u,setup,p⟩ := r.setup
  obtain ⟨t,st,op,mode,valid,_,eq,next⟩ := PathBudget.first_steps p.pc
  have call := Unary.Run.hash h op mode valid (by rw [eq]; rfl)
  rw [eq,a.packet p] at call
  obtain ⟨v,tail,f⟩ := next (h (query k l lf tree x y))
  have trace := (((Unary.Run.steps h setup).trans (Unary.Run.steps h st)).trans call).trans
    (Unary.Run.steps h tail)
  rw [p.index,a.leaf,orderCost] at trace
  rw [show setupCost k l + (8+jump lf+23) + 1 + 13 = instructions k l lf by
        unfold instructions; omega,
      show setupCost k l + (8+jump lf+23) + 0 + 16 = ordinary k l lf by
        unfold ordinary; omega] at trace
  exact ⟨v,finish r a p f,trace⟩

end Alias29.U2752.Verifier.TreeHead
