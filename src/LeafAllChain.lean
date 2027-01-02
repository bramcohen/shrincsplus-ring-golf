import LeafFoldChains
import LeafToMark2752

/-! The HT3 Horner-to-mark and endpoint-to-next-chain boundaries.
The same invariant is used for all 22 chains on each deployed image. -/

namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1100000

def signed (m : Mode) : Bool := decide (m = .sign)

theorem image_eq (m : Mode) : LeafPoly.image (signed m) = m.image := by cases m <;> rfl
theorem chain_eq (m : Mode) : LeafPoly.chain (signed m) = m.chain := by cases m <;> rfl
theorem mark_eq (m : Mode) : LeafPoly.mark (signed m) = m.mark := by cases m <;> rfl
theorem leaf_eq (m : Mode) : LeafPoly.leaf (signed m) = m.leaf := by cases m <;> rfl

variable {m : Mode} {s t u : MachineState} {h : Hash}
  {a b c x y z : Nat} {f k d : Nat}

theorem steps (r : Steps m.image s a b t) : Runs m h s t a b 0 := by
  intro fuel
  rw [r.execute, evalWithAnswerFn_map]

theorem join (r : Runs m h s t a b c) (q : Runs m h t u x y z) :
    Runs m h s u (a+x) (b+y) (c+z) := by
  intro fuel
  rw [Nat.add_comm a x, ← Nat.add_assoc, r, q, charge_charge]

theorem price_eq (r : Runs m h s t a b c) (i : a = x) (j : b = y) (l : c = z) :
    Runs m h s t x y z := i ▸ j ▸ l ▸ r

def loopRegs := LeafPoly.chainRegs ++ Fold.modified

/-- The coefficient table and completed triples are outside the loop's
write ranges. The end buffer is 22 consecutive 24-byte triples. -/
def OutsideLoop (m : Mode) (p : Word) :=
  Outside m p ∧ (p.toNat < 0x6000 ∨ 0x6210 ≤ p.toNat)

structure AtChain (m : Mode) (s : MachineState) (f k d : Nat) : Prop where
  pc : s.pc = if d < 22 then m.chain else m.tailPC
  ports : Ports s
  top : s.getReg .x8 = LeafPoly.coeff k
  ends : s.getReg .x28 = 0x6000
  digit : s.getReg .x9 = BitVec.ofNat 64 d
  ptr : Pointers m s (index f d 0)

private theorem stop (hd : d < 22) :
    LeafPoly.lastStep (BitVec.ofNat 64 d) = BitVec.ofNat 64 (last d) := by
  unfold LeafPoly.lastStep last
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show d < 2^64 by omega), show (1 : Word).toNat = 1 from rfl]
  by_cases h : d = 0
  · subst d; rfl
  · rw [if_neg (by omega), if_neg h]
    rfl

theorem prepare (cur : AtChain m s f k d) (hd : d < 22) (pos : 0 < k) (bound : k ≤ 25) :
    ∃ t, Steps m.image s (22+46*k) (25+67*k) t ∧
      LeafPoly.ChainExit s t (signed m) k ∧ Ready m t f d 0 := by
  have pc := cur.pc.trans (if_pos hd)
  obtain ⟨t, run, out⟩ := LeafPoly.chain_run (pc.trans (chain_eq m).symm) pos bound
    cur.top cur.ports.input
  rw [image_eq] at run
  have r := out.regs
  refine ⟨t, run, out, out.pc.trans (mark_eq m), ⟨(r _ (by decide)).trans cur.ports.mode,
    (r _ (by decide)).trans cur.ports.input, (r _ (by decide)).trans cur.ports.len,
    (r _ (by decide)).trans cur.ports.output, (r _ (by decide)).trans cur.ports.radix⟩,
    (r _ (by decide)).trans cur.ends, (r _ (by decide)).trans cur.digit, out.step, ?_, ?_⟩
  · rw [out.last, cur.digit, stop hd]
  · intro sign
    rw [r _ (by decide), r _ (by decide)]
    exact cur.ptr sign

def calls (d : Nat) := last d
def instr (m : Mode) (d : Nat) :=
  if h : d < 22 then (chainPrice m ⟨d,h⟩).1 else 0
def ordinary (m : Mode) (d : Nat) :=
  if h : d < 22 then (chainPrice m ⟨d,h⟩).2 else 0

/-- The actual state at the first mark is retained along with both
traces. In particular, `setup.value` identifies its input as the
Horner result on the current coefficient words. -/
structure Chain (m : Mode) (h : Hash) (s u : MachineState) (f k d : Nat) (t : MachineState) : Prop where
  pre : AtChain m s f k d
  setupRun : Steps m.image s (22+46*k) (25+67*k) t
  setup : LeafPoly.ChainExit s t (signed m) k
  ready : Ready m t f d 0
  body : Runs m h t u (instr m d) (ordinary m d + calls d * ORACLE_QUERY_RISCV_CYCLES) (calls d)
  result : Complete m t u f d
  next : AtChain m u f k (d+1)

theorem Chain.regs (q : Chain m h s u f k d t) : RegsPreserved loopRegs s u :=
  q.setup.regs.trans q.result.regs (by decide) (by decide)

theorem Chain.frame (q : Chain m h s u f k d t) (p : Word) (hp : Outside m p)
    (n0 : p ≠ endpointAddr d) (n8 : p ≠ endpointAddr d + 8)
    (n16 : p ≠ endpointAddr d + 16) : u.getMem p = s.getMem p := by
  have far := hp.1
  exact (q.result.frame p hp n0 n8 n16).trans (q.setup.frame p (by unfold LeafPoly.OutsidePacket; omega))

theorem one (cur : AtChain m s f k d) (hd : d < 22) (hf : f < 412)
    (pos : 0 < k) (bound : k ≤ 25) (h : Hash) :
    ∃ u t, Chain m h s u f k d t := by
  obtain ⟨t, setup, out, ready⟩ := prepare cur hd pos bound
  obtain ⟨u, run, done⟩ := chain_run ⟨d,hd⟩ ready hf h
  have r : RegsPreserved loopRegs s u := out.regs.trans done.regs (by decide) (by decide)
  refine ⟨u, t, cur, setup, out, ready, ?_, done, done.pc, ⟨(r _ (by decide)).trans cur.ports.mode,
    (r _ (by decide)).trans cur.ports.input, (r _ (by decide)).trans cur.ports.len,
    (r _ (by decide)).trans cur.ports.output, (r _ (by decide)).trans cur.ports.radix⟩,
    (r _ (by decide)).trans cur.top, (r _ (by decide)).trans cur.ends, done.digit, done.ptr⟩
  rw [instr, ordinary, dif_pos hd, dif_pos hd]
  exact run

end Alias29.U2752.LeafAll
