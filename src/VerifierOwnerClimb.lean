import VerifierOwnerMerge

/-! Calculate the owner node from the ordered kind-6 calls. The final
record is ordered for the draw without a further parent call. -/
namespace Alias29.U2752.Verifier.LoadedPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Keygen.RootPackets (Pair)
open PathBudget (repeats start handoff Draw)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {k : Fin 4}

def climb (h : Hash) (sig : Wire.Sig2752 k) (tree : ℕ) :
    ℕ → Fin 36 → Word → BitVec 128 → BitVec 128
  | 0, _, _, x => x
  | n+1, i, dir, x => climb h sig tree n (i+1) (dir >>> 1)
      (PathMerge.parent (h (query sig i dir tree x)))

def jumps : ℕ → Word → ℕ
  | 0, _ => 0
  | n+1, dir => jump dir + jumps n (dir >>> 1)

theorem jumps_le (n : ℕ) (dir : Word) : jumps n dir ≤ n := by
  induction n generalizing dir with
  | zero => exact le_rfl
  | succ n ih =>
    rw [jumps]
    have := ih (dir >>> 1)
    unfold jump
    split <;> omega

variable {s t : MachineState} {sig : Wire.Sig2752 k} {i : Fin 36}
  {dir : Word} {tree n : ℕ} {x : BitVec 128}

/-- Every owner iteration completes. The loop returns the calculated
node, a frame for the next reader and its exact execution charges. -/
theorem loop (h : Hash) (a : NodeAt s i dir tree x) (r : Parent.Ready s sig i (n+1))
    (slots : i.val + (n+1) ≤ repeats k 0) :
    ∃ t, Parent.Complete s t sig i (n+1) ∧
      Sibling.current t = (climb h sig tree (n+1) i dir x).toNat ∧
      Unary.Run h s t (61*(n+1) + jumps (n+1) dir) (72*(n+1) + jumps (n+1) dir) (n+1) := by
  induction n generalizing i dir x s with
  | zero =>
    obtain ⟨t,d,run⟩ := merge h a r (by omega)
    refine ⟨t,⟨d.toFrame, ?_, r.tab.keep d.toFrame, d.cursor r.ptr, ?_, d.index,
      ⟨_,d.node⟩, d.bound⟩, d.current, run⟩
    · rw [r.branch d, if_pos rfl]
    · exact BitVec.eq_of_toNat_eq (r.depth_after d)
  | succ n ih =>
    obtain ⟨t,d,first⟩ := merge h a r (by omega)
    obtain ⟨same,next⟩ := r.repeat d
    have step := Parent.successor r.room
    obtain ⟨u,c,current,tail⟩ := ih (a.next d (by have := (length k).2; omega)) next
      (by rw [step]; omega)
    refine ⟨u,⟨d.toFrame.trans c.toFrame, ?_, c.tab, ?_, c.height, ?_, c.last, c.bound⟩,
      current, ?_⟩
    · rw [c.pc,same]
    · rw [c.ptr,step,Nat.add_assoc,Nat.add_comm 1]
    · rw [c.index,d.index,← BitVec.shiftRight_add,Nat.add_comm 1]
    · rw [jumps, show 61*(n+1+1)+(jump dir+jumps (n+1) (dir >>> 1)) =
        61+jump dir+(61*(n+1)+jumps (n+1) (dir >>> 1)) by omega,
        show 72*(n+1+1)+(jump dir+jumps (n+1) (dir >>> 1)) =
        72+jump dir+(72*(n+1)+jumps (n+1) (dir >>> 1)) by omega]
      have run := first.trans tail
      rw [Nat.add_comm 1 (n+1)] at run
      exact run

def ordered (h : Hash) (sig : Wire.Sig2752 k) (tree : ℕ) (dir : Word) (x : BitVec 128) : Pair :=
  let n := repeats k 0
  children sig (handoff k 0) (dir >>> n) (climb h sig tree n (start k 0) dir x)

def instructions (n : ℕ) (dir : Word) := 61*n + 26 + jumps (n+1) dir
def ordinary (n : ℕ) (dir : Word) := 72*n + 35 + jumps (n+1) dir

theorem last_jump (n : ℕ) (dir : Word) :
    jumps (n+1) dir = jumps n dir + jump (dir >>> n) := by
  induction n generalizing dir with
  | zero => simp [jumps]
  | succ n ih =>
    rw [jumps, ih, ← BitVec.shiftRight_add, Nat.add_comm 1 n, jumps, Nat.add_assoc]

theorem to_draw (h : Hash) (pc : s.pc = 7464) (a : NodeAt s (start k 0) dir tree x)
    (r : Parent.Ready s sig (start k 0) (repeats k 0)) :
    let n := repeats k 0
    ∃ v, Draw sig 0 s v ∧ Order.PairAt v (ordered h sig tree dir x) ∧
      Unary.Run h s v (instructions n dir) (ordinary n dir) n := by
  let n := repeats k 0
  obtain ⟨t,c,current,run⟩ := loop (n := PathBudget.rest k 0) h a r (by
    change 0+n ≤ n
    omega)
  obtain ⟨here,hand⟩ := c.owner pc (j := handoff k 0) rfl
  have mask := masks k (handoff k 0) (by change 0+n ≤ n; omega)
  obtain ⟨u,read,d⟩ := Order.read hand.entry hand.site (.inl mask)
  obtain ⟨v,setup,out⟩ := d.owner_draw here
  have index : t.getReg .x22 = dir >>> n := by rw [c.index, a.index]; rfl
  refine ⟨v,⟨t,t,c,hand,out⟩,?_,?_⟩
  · rw [pair_eq sig _ index current] at out
    exact out.toPairAt
  · have all := run.trans (Unary.Run.steps h (read.trans setup))
    rw [Order.count, Order.cycles, Sibling.count, Sibling.cycles, if_pos mask, if_pos mask,
      index, cost] at all
    change Unary.Run h s v (instructions n dir) (ordinary n dir) n
    rw [instructions,ordinary,last_jump]
    rw [show 61*n+26+(jumps n dir+jump (dir >>> n)) =
      61*n+jumps n dir+(15+(8+jump (dir >>> n))+3) by omega,
      show 72*n+35+(jumps n dir+jump (dir >>> n)) =
      72*n+jumps n dir+(24+(8+jump (dir >>> n))+3) by omega]
    exact all

end Alias29.U2752.Verifier.LoadedPath
