import LeafMarkRound
import LeafMarkEnd

/-! Complete plain HT3 chains from the first mark to the next chain,
for every fixed answer function and any following interpreter fuel. -/

namespace Alias29.U2752.LeafMark
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery mkQuery_blocks)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

variable {m : Mode} {s t u : MachineState} {h : Hash} {f d k n : Nat}

structure Ready (m : Mode) (s : MachineState) (f d k : Nat) : Prop where
  pc : s.pc = m.mark
  ports : Ports s
  ends : s.getReg .x28 = 0x6000
  digit : s.getReg .x9 = BitVec.ofNat 64 d
  step : s.getReg .x29 = BitVec.ofNat 64 k
  stop : s.getReg .x23 = BitVec.ofNat 64 (last d)
  ptr : Pointers m s (index f d k)

def Runs (m : Mode) (h : Hash) (s t : MachineState) (k c b : Nat) : Prop :=
  ∀ fuel, evalWithAnswerFn h (Riscv.execute m.image (fuel+k) s) =
    (evalWithAnswerFn h (Riscv.execute m.image fuel t)).charge c b

private theorem Runs.trans {a b c i j l : Nat} (x : Runs m h s t a b c)
    (y : Runs m h t u i j l) : Runs m h s u (a+i) (b+j) (c+l) := by
  intro fuel
  rw [Nat.add_comm a i, ← Nat.add_assoc, x, y, charge_charge]

private theorem ordinary {a b : Nat} (trace : Steps m.image s a b t) : Runs m h s t a b 0 := by
  intro fuel
  rw [trace.execute, evalWithAnswerFn_map]

private theorem call (op : fetch m.image s = some (.base .ECALL))
    (mode : s.getReg .x5 = 0) (valid : hashArgumentsValid s = true)
    (one : (hashInput s).blocks = 1) :
    Runs m h s (writeHash s (h (hashInput s))) 1 ORACLE_QUERY_RISCV_CYCLES 1 := by
  intro fuel
  rw [execute_hash fuel op mode valid, evalWithAnswerFn_bind, evalWithAnswerFn_map, one, Nat.mul_one]
  rfl

/-- The packet and answer scratch, plus the two mark regions in the
signer. The tree index inside the packet is preserved.
The endpoint array is separate. -/
def Outside (m : Mode) (a : Word) :=
  (a.toNat < 0x2000 ∨ 0x2060 ≤ a.toNat ∨ a.toNat = 0x2008) ∧
  (m = .sign → (a.toNat < 0x830000 ∨ 0x830000 + 16*389340 ≤ a.toNat) ∧
    (a.toNat < 0xe40000 ∨ 0xe40000 + 4*389340 ≤ a.toNat))

private theorem keep {i : Nat} (e : Effect m s t i) (hi : i < 389340) (a : Word)
    (ha : Outside m a) : t.getMem a = s.getMem a := by
  cases m with
  | keygen => exact e a
  | sign =>
    have bounds := ha.2 rfl
    have a0 := low_nat hi
    have a8 := low8_nat hi
    have ah := high_nat hi
    have aa := alignToDword_toNat (high i)
    exact Written.frame e a (ne_of_apply_ne BitVec.toNat (by omega))
      (ne_of_apply_ne BitVec.toNat (by omega)) (ne_of_apply_ne BitVec.toNat (by omega))

def dirty : List Reg := [.x6,.x9,.x13,.x14,.x15,.x20,.x24,.x29]

private theorem one (ready : Ready m s f d k) (hf : f < 412)
    (hd : d < 13) (hk : k < last d) (h : Hash) :
    ∃ t, Runs m h s t (leftCost m + 22) (leftCost m + 24 + ORACLE_QUERY_RISCV_CYCLES) 1 ∧
      Ready m t f d (k+1) ∧ RegsPreserved dirty s t ∧
      ∀ a, Outside m a → t.getMem a = s.getMem a := by
  have bound : d < 22 := by omega
  obtain ⟨b, wb, pc, ptr, rb, eb⟩ := mark ready.pc hf bound hk.le ready.step ready.stop ready.ptr
  rw [if_neg hk.ne] at pc
  obtain ⟨r, br, pr, rr, mr⟩ := select_run pc
    ((rb .x9 (by cases m <;> decide)).trans ready.digit) bound
  rw [if_pos hd] at pr
  have before (x : Reg) (hx : x ∉ [.x6,.x20,.x24]) : r.getReg x = s.getReg x := by
    simp at hx
    exact (rr x (by simp [hx.2.1])).trans (rb x (by cases m <;> simp [changes, hx.1, hx.2.2]))
  have ports : Ports r := ⟨(before _ (by decide)).trans ready.ports.mode,
    (before _ (by decide)).trans ready.ports.input, (before _ (by decide)).trans ready.ports.len,
    (before _ (by decide)).trans ready.ports.output, (before _ (by decide)).trans ready.ports.radix⟩
  obtain ⟨q, rq, pq, op, ports', valid, query, qr, mq⟩ := header_tree pr ports
  have blocks : (hashInput q).blocks = 1 := by rw [query, mkQuery_blocks]
  obtain ⟨v, qv, pv, step, _, rv, mv⟩ := answer_run pq ports' (h (hashInput q))
  have all := ((ordinary ((wb.trans br).trans rq)).trans
    (call (h := h) op ports'.mode valid blocks)).trans (ordinary qv)
  have cost : leftCost m + 1 + 2 + 7 + ORACLE_QUERY_RISCV_CYCLES + 14 =
      leftCost m + 24 + ORACLE_QUERY_RISCV_CYCLES := by omega
  rw [cost] at all
  have carry (x : Reg) (hx : x ∉ scratch) : v.getReg x = b.getReg x := by
    simp [scratch] at hx
    exact (rv x (by simp [scratch, hx])).trans
      ((qr x (by simp [hx])).trans (rr x (by simp [hx])))
  have frame (x : Reg) (hx : x ∉ [.x6,.x13,.x14,.x15,.x20,.x24,.x29]) :
      v.getReg x = s.getReg x := by
    simp at hx
    exact (carry x (by simp [scratch, hx])).trans (rb x (by cases m <;> simp [changes, hx]))
  refine ⟨v, all, ⟨pv, ⟨(frame _ (by decide)).trans ready.ports.mode,
    (frame _ (by decide)).trans ready.ports.input, (frame _ (by decide)).trans ready.ports.len,
    (frame _ (by decide)).trans ready.ports.output, (frame _ (by decide)).trans ready.ports.radix⟩,
    (frame _ (by decide)).trans ready.ends, (frame _ (by decide)).trans ready.digit, ?_,
    (frame _ (by decide)).trans ready.stop, ?_⟩, ?_, ?_⟩
  · rw [step, qr _ (by decide), before _ (by decide), ready.step, BitVec.ofNat_add]
    rfl
  · intro sign
    rw [carry _ (by decide), carry _ (by decide)]
    exact ptr sign
  · intro x hx
    simp [dirty] at hx
    exact frame x (by simp [hx])
  · intro a ha
    have far := ha.1
    rw [mv _ (by omega), mq _ (by omega), mr, keep eb (index_lt hf bound hk.le) a ha]

private theorem repeat_plain (ready : Ready m s f d k) (hf : f < 412)
    (hd : d < 13) (h : Hash) (n : Nat) (total : k+n = last d) :
    ∃ t, Runs m h s t ((leftCost m + 22)*n)
        ((leftCost m + 24 + ORACLE_QUERY_RISCV_CYCLES)*n) n ∧
      Ready m t f d (last d) ∧ RegsPreserved dirty s t ∧
      ∀ a, Outside m a → t.getMem a = s.getMem a := by
  induction n generalizing s k with
  | zero =>
    rw [Nat.add_zero] at total
    subst k
    refine ⟨s, ?_, ready, .refl _ _, fun _ _ => rfl⟩
    intro fuel
    simp
  | succ n ih =>
    obtain ⟨u, su, next, ru, mu⟩ := one ready hf hd (by omega) h
    obtain ⟨t, ut, exit, rt, mt⟩ := ih next (by omega)
    have run := su.trans ut
    rw [Nat.mul_succ, Nat.mul_succ]
    rw [Nat.add_comm (leftCost m + 22), Nat.add_comm (leftCost m + 24 + ORACLE_QUERY_RISCV_CYCLES),
      Nat.add_comm 1] at run
    exact ⟨t, run, exit, fun r hr => (rt r hr).trans (ru r hr),
      fun a ha => (mt a ha).trans (mu a ha)⟩

structure Finished (m : Mode) (s t : MachineState) (f d : Nat) : Prop where
  pc : t.pc = if d+1 < 22 then m.chain else m.tailPC
  digit : t.getReg .x9 = BitVec.ofNat 64 (d+1)
  ptr : Pointers m t (index f (d+1) 0)
  regs : RegsPreserved dirty s t
  lo : t.getMem (endpointAddr d) = t.getReg .x13
  mid : t.getMem (endpointAddr d + 8) = t.getReg .x14
  hi : t.getMem (endpointAddr d + 16) = t.getReg .x15
  frame : ∀ a, Outside m a → a ≠ endpointAddr d → a ≠ endpointAddr d + 8 →
    a ≠ endpointAddr d + 16 → t.getMem a = s.getMem a

/-- The last mark is saved even when no more HASH calls are needed.
This includes the nine absorbing chains. -/
theorem terminal (ready : Ready m s f d (last d)) (hf : f < 412) (hd : d < 22) :
    ∃ t, Steps m.image s (leftCost m + 10) (leftCost m + 13) t ∧ Finished m s t f d := by
  obtain ⟨u, su, pc, ptr, ru, effect⟩ :=
    mark ready.pc hf hd le_rfl ready.step ready.stop ready.ptr
  rw [if_pos rfl] at pc
  obtain ⟨t, ut, pt, digit, regs, lo, mid, hi, mt⟩ :=
    endpoint pc ((ru _ (by cases m <;> decide)).trans ready.digit) hd
      ((ru _ (by cases m <;> decide)).trans ready.ends)
  rw [next_chain] at ptr
  refine ⟨t, su.trans ut, pt, digit, ?_, ?_, lo.trans (regs _ (by decide)).symm,
    mid.trans (regs _ (by decide)).symm, hi.trans (regs _ (by decide)).symm, ?_⟩
  · intro sign
    rw [regs _ (by decide), regs _ (by decide)]
    exact ptr sign
  · intro r hr
    simp [dirty] at hr
    exact (regs r (by simp [hr])).trans (ru r (by cases m <;> simp [changes, hr]))
  · intro a ha n0 n8 n16
    exact (mt a n0 n8 n16).trans (keep effect (index_lt hf hd le_rfl) a ha)

/-- An entire plain chain. The formula charges the one-block oracle
call at each step, then the final mark and three-word endpoint store.
There are 41 calls on digit zero and 42 on digits 1 through 12. -/
theorem plain_run (ready : Ready m s f d 0) (hf : f < 412) (hd : d < 13) (h : Hash) :
    ∃ t, Runs m h s t ((leftCost m + 22)*last d + (leftCost m + 10))
        ((leftCost m + 24 + ORACLE_QUERY_RISCV_CYCLES)*last d + (leftCost m + 13)) (last d) ∧
      Finished m s t f d := by
  obtain ⟨u, su, exit, ru, mu⟩ := repeat_plain ready hf hd h (last d) (Nat.zero_add _)
  obtain ⟨t, ut, done⟩ := terminal exit hf (by omega)
  exact ⟨t, su.trans (ordinary ut), done.pc, done.digit, done.ptr,
    fun r hr => (done.regs r hr).trans (ru r hr), done.lo, done.mid, done.hi,
    fun a ha n0 n8 n16 => (done.frame a ha n0 n8 n16).trans (mu a ha)⟩

end Alias29.U2752.LeafMark
