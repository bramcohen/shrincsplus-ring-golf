import VerifierPathBudget2752

/-! From the completed hypertree climb through the lower-layer
handoff. The current child and direction are the final values, after
all repeating edges. No HASH is issued before the next draw. -/
namespace Alias29.U2752.Verifier.PathLast
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup (Node)
open PathBudget (start repeats handoff Draw)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open Wire (pathMod)
open Keygen.RootPackets (Pair)

variable {k l : Fin 4} {sig : Wire.Sig2752 k} {s t : MachineState}
  {x : Node} {dir : Word}

/-- The reader's original PC and layer, its completed climb and the
two exact outputs used by the final sibling reader or top edge. -/
structure Climb (s t : MachineState) (sig : Wire.Sig2752 k) (l : Fin 4)
    (x : Node) (dir : Word) : Prop extends
    Parent.Complete s t sig (start k l.succ) (repeats k l.succ) where
  reader : s.pc = 11264
  layer : (s.getReg .x23).toNat = l.val
  node : t.getReg .x21 ++ t.getReg .x20 = x
  direction : t.getReg .x22 = dir

theorem Climb.at_test (c : Climb s t sig l x dir) : t.pc = 11696 := by
  rw [c.pc, c.reader]
  rfl

theorem Climb.current (c : Climb s t sig l x dir) : Sibling.current t = x.toNat := by
  rw [← c.node, BitVec.toNat_append, Nat.or_comm, nat_lor_eq_add_of_shift (t.getReg .x20).isLt,
    Nat.mul_comm]
  rfl

/-- All three handoffs use the split reconstruction, independently of
the two short-path bits. -/
theorem moduli : ∀ (k : Fin 4) (i : Fin 3),
    let m := pathMod k (handoff k i.succ)
    m = [124,78,90].getD i.val 0 ∧ m &&& (m-1) ≠ 0 := by decide +kernel

def low (sig : Wire.Sig2752 k) (i : Fin 3) (x : Node) :=
  let j := handoff k i.succ
  Sibling.body (pathMod k j) (sig.path j).val x.toNat

def sibling (sig : Wire.Sig2752 k) (i : Fin 3) (x : Node) :=
  low sig i x + ((sig.path (handoff k i.succ)).val % 131) * 2^120

def children (sig : Wire.Sig2752 k) (i : Fin 3) (x : Node) (dir : Word) : Pair :=
  Last.ordered dir x (BitVec.ofNat 128 (sibling sig i x))

variable {i : Fin 3} {u : MachineState}

theorem sibling_lt (ok : low sig i x < 2^120) : sibling sig i x < 131 * 2^120 := by
  unfold sibling
  omega

private theorem dispatch (c : Climb s t sig i.castSucc x dir) :
    ∃ u, Steps image t 2 2 u ∧ u.pc = 11704 ∧ Parent.Handoff t u sig (handoff k i.succ) ∧
      Sibling.current u = x.toNat ∧ u.getReg .x22 = dir := by
  have lower : s.getReg .x23 ≠ 3 := by
    intro eq
    have level : (s.getReg .x23).toNat = i.val := c.layer
    rw [eq, show (3 : Word).toNat = 3 by rfl] at level
    omega
  obtain ⟨u, steps, pc, h⟩ := c.toComplete.lower c.reader lower (j := handoff k i.succ) rfl
  refine ⟨u, steps, pc, h, ?_, (h.regs _ (by decide)).trans c.direction⟩
  rw [← c.current, Sibling.current, h.regs .x20 (by decide), h.regs .x21 (by decide)]
  rfl

private theorem test (cur : Sibling.current u = x.toNat) :
    let j := handoff k i.succ
    Sibling.Good (pathMod k j) (sig.path j).val (Sibling.current u) ↔ low sig i x < 2^120 := by
  dsimp only [Sibling.Good, low]
  rw [cur, or_iff_right (moduli k i).2]

private theorem order (sig : Wire.Sig2752 k) (i : Fin 3)
    (cur : Sibling.current u = x.toNat) (index : u.getReg .x22 = dir) :
    let j := handoff k i.succ
    Order.pair u (pathMod k j) (sig.path j).val = children sig i x dir := by
  dsimp only [Order.pair, children]
  rw [cur, index, BitVec.ofNat_toNat, BitVec.setWidth_eq, recover, if_neg (moduli k i).2]
  rfl

/-- A bad low field stops at the sibling reader's own HALT. The two
dispatch instructions precede the 46 instructions of that reader. -/
theorem Climb.reject (c : Climb s t sig i.castSucc x dir) (bad : 2^120 ≤ low sig i x) :
    ∃ v, v.pc = 11884 ∧ v.getReg .x10 = 1 ∧ (∀ w, v.getMem w = t.getMem w) ∧
      ∀ fuel, Riscv.execute image (fuel + 48) t = pure ⟨.failure, v, 93, 0⟩ := by
  obtain ⟨u, steps, pc, h, cur, _⟩ := dispatch c
  obtain ⟨v, r, halt⟩ := h.entry.halt h.site (fun good => (not_lt.mpr bad) ((test cur).mp good))
  refine ⟨v, ?_, r.status, fun w => (r.mem w).trans (h.mem w), ?_⟩
  · rw [r.pc, pc]
    rfl
  · intro fuel
    rw [show fuel + 48 = fuel + 46 + 2 from rfl, steps.execute, halt, map_pure]
    rfl

/-- In addition to the cursor, layer and control row supplied by Draw,
record the actual outgoing children and preservation of every word. -/
structure Next (s t v : MachineState) (sig : Wire.Sig2752 k) (i : Fin 3)
    (x : Node) (dir : Word) : Prop extends Order.PairAt v (children sig i x dir) where
  draw : Draw sig i.succ s v
  pc : v.pc = 8188
  bound : x.toNat < 131 * 2^120 ∧ sibling sig i x < 131 * 2^120
  mem : ∀ w, v.getMem w = t.getMem w

private theorem branch (dir : Word) : Order.cost dir = 8 + dir.toNat % 2 := by
  unfold Order.cost
  split <;> omega

/-- Exact zero-block prefix for HT0, HT1 and HT2. The original row
register is needed only on the continuing branch. -/
theorem Climb.next_draw (c : Climb s t sig i.castSucc x dir)
    (control : s.getReg .x4 = Order.row i.val) (ok : low sig i x < 2^120) :
    ∃ v, Steps image t (60 + dir.toNat % 2) (105 + dir.toNat % 2) v ∧ Next s t v sig i x dir := by
  obtain ⟨u, steps, pc, h, cur, index⟩ := dispatch c
  obtain ⟨w, read, pair⟩ := Order.read h.entry h.site ((test cur).mpr ok)
  obtain ⟨v, back, out⟩ := pair.next_draw pc i
    (by rw [h.regs .x23 (by decide), c.regs .x23 (by decide), c.layer]; rfl)
    (by rw [h.regs .x4 (by decide), c.regs .x4 (by decide), control])
  have run := (steps.trans read).trans back
  rw [Order.count, Order.cycles, Sibling.count, Sibling.cycles, if_neg (moduli k i).2,
    if_neg (moduli k i).2, index, branch,
    show 2 + (46 + (8 + dir.toNat % 2)) + 4 = 60 + dir.toNat % 2 by omega,
    show 2 + (91 + (8 + dir.toNat % 2)) + 4 = 105 + dir.toNat % 2 by omega] at run
  exact ⟨v, run, (order sig i cur index) ▸ out.toPairAt,
    ⟨t, u, c.toComplete, h, out⟩, out.pc,
    ⟨c.current ▸ c.bound, sibling_lt ok⟩, fun w => (out.mem w).trans (h.mem w)⟩

/-- The remainder after a continuing handoff may be any execution
from the draw. Its HASH counts are unchanged. -/
theorem Climb.resume (c : Climb s t sig i.castSucc x dir)
    (control : s.getReg .x4 = Order.row i.val) (ok : low sig i x < 2^120) :
    ∃ v, Next s t v sig i x dir ∧ ∀ (h : Hash) (fuel : ℕ),
      evalWithAnswerFn h (Riscv.execute image (fuel + (60 + dir.toNat % 2)) t) =
        (evalWithAnswerFn h (Riscv.execute image fuel v)).charge (105 + dir.toNat % 2) 0 := by
  obtain ⟨v, steps, next⟩ := c.next_draw control ok
  refine ⟨v, next, ?_⟩
  intro h fuel
  rw [steps.execute, evalWithAnswerFn_map]

end Alias29.U2752.Verifier.PathLast
