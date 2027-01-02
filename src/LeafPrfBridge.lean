import LeafAllStart
import TreeLeafPrf2752

namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

section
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
end

section
variable {m : Mode} {s t : MachineState} {h : Hash} {g : Nat}

def groupSteps (m : Mode) (g : Nat) :=
  conversionSteps g + (ordinarySteps m g * LeafMark.size g + extra g)
def groupCycles (m : Mode) (g : Nat) :=
  conversionCycles g + (ordinaryCycles m g * LeafMark.size g + extra g)
def groupCalls (g : Nat) := 923 * LeafMark.size g
def groupRegs := conversionRegs ++ leafRegs

structure Group (m : Mode) (h : Hash) (s t : MachineState) (g : Nat) : Prop where
  pc : t.pc = afterPC m g (s.getReg .x1)
  dst : t.getReg .x3 = triples (12*g+LeafMark.size g)
  leaf : t.getReg .x4 = BitVec.ofNat 64 (12*g+LeafMark.size g)
  ports : Ports t
  regs : RegsPreserved groupRegs s t
  frame : ∀ p, LeafPoly.OutsideCoeffs p → OutsideLeaves m g 0 p → t.getMem p = s.getMem p
  exports : ∀ j < LeafMark.size g, Written m h t g j
  trace : ∃ u, Converted m s u g ∧ Finished m h u t g 0

/-- The PRF has already returned. Conversion runs once per group, and
the last branch uses the actual leaf count, including group 34. -/
theorem group (entry : CoeffEntry m s g) (hg : g < 35) (h : Hash) :
    ∃ t, Runs m h s t (groupSteps m g) (groupCycles m g) (groupCalls g) ∧ Group m h s t g := by
  obtain ⟨u, setup, q⟩ := convert entry
  have pos : 0 < LeafMark.size g := by unfold LeafMark.size; omega
  have count : LeafMark.size g - 1 + 1 = LeafMark.size g := by omega
  obtain ⟨t, path, finish⟩ := leaves (LeafMark.size g - 1) q.first (by omega) h
  rw [count] at path
  refine ⟨t, price_eq (join (steps setup) path) rfl rfl (Nat.zero_add _),
    by rw [finish.pc, q.regs .x1 (by decide)], finish.dst, finish.leaf, finish.ports,
    q.regs.trans finish.regs (by decide) (by decide), ?_,
    fun j bound => finish.exports j (Nat.zero_le _) bound, u, q, finish⟩
  exact fun p ha hb => (finish.frame p hb).trans (q.frame p ha)

theorem Group.next (q : Group m h s t g) (hg : g < 34) :
    t.pc = m.group ∧ t.getReg .x3 = triples (12*(g+1)) ∧
      t.getReg .x4 = BitVec.ofNat 64 (12*(g+1)) := by
  rw [q.pc, afterPC, if_pos hg, q.dst, q.leaf, full_size hg, Nat.mul_succ]
  exact ⟨rfl,rfl,rfl⟩

theorem Group.ret (q : Group m h s t 34) :
    t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x3 = triples 412 ∧ t.getReg .x4 = 412 :=
  ⟨q.pc,q.dst,q.leaf⟩

/-- Concrete group sizes, costs and HASH blocks, including conversion. -/
theorem full_prices (hg : g < 34) :
    groupSteps .keygen g = 853369 ∧ groupCycles .keygen g = 2536933 ∧
    groupSteps .sign g = 910165 ∧ groupCycles .sign g = 2593765 ∧ groupCalls g = 11076 := by
  simp only [groupSteps, groupCycles, groupCalls, conversionSteps, conversionCycles,
    ordinarySteps, ordinaryCycles, extra, digits, limbs, full_size hg, if_pos hg]
  decide

theorem short_prices :
    groupSteps .keygen 34 = 196898 ∧ groupCycles .keygen 34 = 717878 ∧
    groupSteps .sign 34 = 215830 ∧ groupCycles .sign 34 = 736822 ∧ groupCalls 34 = 3692 := by
  decide
end

def prologue : Mode → Word | .keygen => 5956 | .sign => 24068

theorem prf_at (m : Mode) : CodeAt m.image (prologue m) TreeLeaf.code := by
  cases m with
  | keygen => exact TreeLeaf.keygen_at
  | sign => exact TreeLeaf.signer_at

variable {m : Mode} {s t : MachineState} {g : Nat} {seed : BitVec 128}
  {answers : List (BitVec 256)}

theorem CoeffEntry.of_prf (q : TreeLeaf.Coefficients (prologue m) s g answers) :
    CoeffEntry m s g := by
  have pc : prologue m + 184 = LeafPoly.coefficient (signed m) := by cases m <;> rfl
  have ptr : TreeLeaf.dst (TreeLeaf.calls g) = LeafPoly.limb (limbs g) := by
    unfold TreeLeaf.dst TreeLeaf.calls LeafPoly.limb limbs TreeLeaf.size LeafMark.size
    congr 1
    omega
  exact ⟨⟨⟨q.answers, q.radix, q.middle, q.high, q.divisor⟩,
    q.pc.trans pc, q.src, q.stop.trans ptr, q.coefs, q.digits⟩,
    q.triples, q.leaf, q.zero, q.leaves, q.bytes, q.position⟩

def throughCost (g : Nat) :=
  (TreeLeaf.groupCost g).add ⟨conversionSteps g, conversionCycles g, 0, 0⟩

/-- From an actual group head, execute the PRF queries and every
coefficient pass up to the first leaf instruction. -/
theorem through (ready : TreeLeaf.Ready (prologue m) s g) (hg : g < 35)
    (sk : TreeLeaf.Seed s seed) :
    SimRun m.image s (TreeLeaf.queries seed g) (throughCost g).steps (fun t as k =>
      ∃ u, TreeLeaf.Coefficients (prologue m) u g as ∧ TreeLeaf.Preserved s u g ∧
        Converted m u t g ∧ k = throughCost g) := by
  have prefixRun := TreeLeaf.run_group (prf_at m) ready hg sk
  refine prefixRun.then_steps_var (M := conversionSteps g) ?_
  rintro u as k ⟨q, kept, rfl⟩ -
  obtain ⟨t, trace, done⟩ := convert (CoeffEntry.of_prf q)
  exact ⟨_,_,t,le_rfl,trace,u,q,kept,done,rfl⟩

/-- Run all leaves directly from the PRF exit. No additional
machine-state or arithmetic premises are needed. -/
theorem from_prf (q : TreeLeaf.Coefficients (prologue m) s g answers)
    (hg : g < 35) (h : Hash) :
    ∃ t, Runs m h s t (groupSteps m g) (groupCycles m g) (groupCalls g) ∧
      Group m h s t g := group (CoeffEntry.of_prf q) hg h

theorem full_cost (hg : g < 34) : throughCost g = ⟨117362, 173645, 13, 13⟩ := by
  have h : TreeLeaf.size g = 12 := full_size hg
  simp only [throughCost, TreeLeaf.groupCost, TreeLeaf.capStep, TreeLeaf.calls,
    conversionSteps, conversionCycles, limbs, digits, full_size hg, h, if_neg (show g ≠ 34 by omega)]
  decide

theorem short_cost : throughCost 34 = ⟨16353, 24564, 5, 5⟩ := by decide

end Alias29.U2752.LeafAll
