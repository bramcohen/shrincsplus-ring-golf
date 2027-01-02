import LeafAllStart

/-! Iterate complete HT3 leaves to the end of a group. The nine-word
outputs already written remain intact through every subsequent leaf. -/

namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

variable {m : Mode} {s t : MachineState} {h : Hash} {g j : Nat}

def afterPC (m : Mode) (g : Nat) (ret : Word) :=
  if g < 34 then m.group else ret &&& ~~~1#64

def OutsideLeaves (m : Mode) (g j : Nat) (p : Word) :=
  OutsideLoop m p ∧ (p.toNat < 0x80000 + 72*(12*g+j) ∨
    0x80000 + 72*(12*g+LeafMark.size g) ≤ p.toNat)

def Written (m : Mode) (h : Hash) (t : MachineState) (g j : Nat) :=
  ∃ a b, Outcome m h a b g j ∧ ∀ i < 9,
    t.getMem (triples (12*g+j) + BitVec.ofNat 64 (8*i)) =
      b.getMem (triples (12*g+j) + BitVec.ofNat 64 (8*i))

structure Finished (m : Mode) (h : Hash) (s t : MachineState) (g j : Nat) : Prop where
  pc : t.pc = afterPC m g (s.getReg .x1)
  dst : t.getReg .x3 = triples (12*g+LeafMark.size g)
  leaf : t.getReg .x4 = BitVec.ofNat 64 (12*g+LeafMark.size g)
  ports : Ports t
  regs : RegsPreserved leafRegs s t
  frame : ∀ p, OutsideLeaves m g j p → t.getMem p = s.getMem p
  exports : ∀ l, j ≤ l → l < LeafMark.size g → Written m h t g l

private theorem earlier (m : Mode) (hj : j < LeafMark.size g) (i : Nat) (hi : i < 9) :
    OutsideLeaves m g (j+1) (triples (12*g+j) + BitVec.ofNat 64 (8*i)) := by
  have hf : 12*g+j < 412 := by unfold LeafMark.size at hj; omega
  unfold OutsideLeaves OutsideLoop Outside
  rw [BitVec.toNat_add, triples_nat hf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (show 8*i < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨⟨⟨by omega, fun _ => ⟨by omega, by omega⟩⟩, by omega⟩, by omega⟩

private theorem last_leaf (q : Outcome m h s t g j) (last : j+1 = LeafMark.size g) :
    Finished m h s t g j := by
  obtain ⟨_,_,_,out⟩ := q.trace
  have eq : 12*g+LeafMark.size g = 12*g+j+1 := by omega
  refine ⟨q.pc.trans (if_neg (by omega)), by rw [eq, out.dst], by rw [eq, out.leaf],
    q.ports, q.regs, ?_, ?_⟩
  · intro p hp
    apply q.frame p
    exact ⟨hp.1, by rw [← eq]; exact hp.2⟩
  · intro l lo hi
    have same : l = j := by omega
    subst l
    exact ⟨_,_,q,fun _ _ => rfl⟩

private theorem combine {u : MachineState} (q : Outcome m h s u g j) (hj : j < LeafMark.size g)
    (r : Finished m h u t g (j+1)) : Finished m h s t g j := by
  refine ⟨by rw [r.pc, q.regs .x1 (by decide)], r.dst, r.leaf, r.ports,
    fun x hx => (r.regs x hx).trans (q.regs x hx), ?_, ?_⟩
  · intro p hp
    have far := hp.2
    exact (r.frame p ⟨hp.1, by omega⟩).trans (q.frame p ⟨hp.1, by omega⟩)
  · intro l lo hi
    rcases Nat.eq_or_lt_of_le lo with rfl | later
    · exact ⟨_,_,q,fun i h => r.frame _ (earlier m hj i h)⟩
    · exact r.exports l later hi

def ordinarySteps (m : Mode) (g : Nat) :=
  (if m = .sign then 10 else 2) + ((22 + 46 * digits g) * 22 + instructions m) + 22
def ordinaryCycles (m : Mode) (g : Nat) :=
  (if m = .sign then 13 else 2) +
    ((25 + 67 * digits g) * 22 + residual m + 923 * ORACLE_QUERY_RISCV_CYCLES) + 22
def extra (g : Nat) := if g < 34 then 2 else 3

/-- From any leaf in the group to the next group or the caller. -/
theorem leaves (n : Nat) (cur : Entry m s g j) (stop : j+(n+1) = LeafMark.size g) (h : Hash) :
    ∃ t, Runs m h s t (ordinarySteps m g * (n+1) + extra g)
      (ordinaryCycles m g * (n+1) + extra g) (923*(n+1)) ∧ Finished m h s t g j := by
  induction n generalizing s j with
  | zero =>
    obtain ⟨t, run, q⟩ := run cur (by omega) h
    have tailCost : exitCost g j = 22 + extra g := by
      rw [exitCost, if_neg (show ¬j+1 < LeafMark.size g by omega), extra]
      split <;> rfl
    refine ⟨t, price_eq run ?_ ?_ rfl, last_leaf q stop⟩
    · rw [leafSteps, tailCost, ordinarySteps, Nat.mul_one]
      exact (Nat.add_assoc _ _ _).symm
    · rw [leafCycles, tailCost, ordinaryCycles, Nat.mul_one]
      exact (Nat.add_assoc _ _ _).symm
  | succ n ih =>
    have more : j+1 < LeafMark.size g := by omega
    obtain ⟨u, first, q⟩ := run cur (by omega) h
    obtain ⟨t, tail, finish⟩ := ih (q.next_leaf more) (by omega)
    have a : leafSteps m g j = ordinarySteps m g := by rw [leafSteps, exitCost, if_pos more]; rfl
    have b : leafCycles m g j = ordinaryCycles m g := by rw [leafCycles, exitCost, if_pos more]; rfl
    refine ⟨t, price_eq (join first tail) ?_ ?_ ?_, combine q (by omega) finish⟩
    · rw [a, Nat.mul_succ _ (n+1)]
      omega
    · rw [b, Nat.mul_succ _ (n+1)]
      omega
    · omega

end Alias29.U2752.LeafAll
