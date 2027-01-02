import LeafFoldSelect
import LeafMarkPlain

/-! The nine absorbing HT3 chains. At each round the paired operands
are read from the endpoint array before the HASH header stores. -/

namespace Alias29.U2752.LeafMark.Fold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery_blocks)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

variable {m : Mode} {s t : MachineState} {f k : Nat}

def roundSteps (m : Mode) (i : Fin 9) (k : Nat) :=
  leftCost m + 22 + steps i k

def roundCycles (m : Mode) (i : Fin 9) (k : Nat) :=
  leftCost m + 24 + cycles i k + ORACLE_QUERY_RISCV_CYCLES

def modified : List Reg := [.x6,.x9,.x13,.x14,.x15,.x20,.x21,.x22,.x24,.x29]

private theorem keep_marks {j : Nat} (e : Effect m s t j) (bound : j < 389340)
    (a : Word) (ha : Outside m a) : t.getMem a = s.getMem a := by
  cases m with
  | keygen => exact e a
  | sign =>
    have bounds := ha.2 rfl
    have a0 := low_nat bound
    have a8 := low8_nat bound
    have ah := high_nat bound
    have aa := alignToDword_toNat (high j)
    exact Written.frame e a (ne_of_apply_ne BitVec.toNat (by omega))
      (ne_of_apply_ne BitVec.toNat (by omega)) (ne_of_apply_ne BitVec.toNat (by omega))

theorem one (i : Fin 9) (ready : Ready m s f (13+i.val) k)
    (hf : f < 412) (hk : k < 42) (h : Hash) :
    ∃ t, Runs m h s t (roundSteps m i k) (roundCycles m i k) 1 ∧
      Ready m t f (13+i.val) (k+1) ∧ RegsPreserved modified s t ∧
      ∀ a, Outside m a → t.getMem a = s.getMem a := by
  have hd : 13+i.val < 22 := by omega
  have lessLast : k < last (13+i.val) := by simp [last, hk]
  obtain ⟨b, sb, pc, ptr, rb, eb⟩ :=
    mark ready.pc hf hd lessLast.le ready.step ready.stop ready.ptr
  rw [if_neg lessLast.ne] at pc
  obtain ⟨r, br, pr, rr, mr⟩ := select_run pc
    ((rb .x9 (by cases m <;> decide)).trans ready.digit) hd
  rw [if_neg (by omega)] at pr
  have beforeRoute (x : Reg) (hx : x ∉ [.x6,.x20,.x24]) : r.getReg x = s.getReg x := by
    simp at hx
    exact (rr x (by simp [hx.2.1])).trans (rb x (by cases m <;> simp [changes, hx.1, hx.2.2]))
  obtain ⟨u, ru, pu, pair⟩ := select_pair (m := m) i hk pr
    ((beforeRoute _ (by decide)).trans ready.digit) ((beforeRoute _ (by decide)).trans ready.step)
    ((beforeRoute _ (by decide)).trans ready.ports.input)
    ((beforeRoute _ (by decide)).trans ready.ends)
  have beforePack (x : Reg) (hx : x ∉ [.x6,.x15,.x20,.x21,.x22,.x24]) :
      u.getReg x = s.getReg x := by
    simp at hx
    exact (pair.regs x (by simp [changed,hx])).trans (beforeRoute _ (by simp [hx]))
  have ports : Ports u := ⟨(beforePack _ (by decide)).trans ready.ports.mode,
    (beforePack _ (by decide)).trans ready.ports.input, (beforePack _ (by decide)).trans ready.ports.len,
    (beforePack _ (by decide)).trans ready.ports.output, (beforePack _ (by decide)).trans ready.ports.radix⟩
  obtain ⟨q, uq, pq, op, ports', valid, query, qr, mq⟩ := header_tree pu ports
  have blocks : (hashInput q).blocks = 1 := by rw [query, mkQuery_blocks]
  obtain ⟨v, qv, pv, step, _, rv, mv⟩ := answer_run pq ports' (h (hashInput q))
  have run : Runs m h s v (roundSteps m i k) (roundCycles m i k) 1 := by
    intro fuel
    have toHash := ((sb.trans br).trans ru).trans uq
    have len : fuel + roundSteps m i k =
        fuel + 11 + 1 + (leftCost m + 1 + 2 + steps i k + 7) := by unfold roundSteps; omega
    rw [len, toHash.execute, evalWithAnswerFn_map, execute_hash _ op ports'.mode valid,
      evalWithAnswerFn_bind, evalWithAnswerFn_map]
    change ((evalWithAnswerFn h (Riscv.execute m.image (fuel + 11)
      (writeHash q (h (hashInput q))))).charge _ _).charge _ _ = _
    rw [qv.execute, evalWithAnswerFn_map, charge_charge, charge_charge, blocks, Nat.mul_one]
    unfold roundCycles
    congr 1
    omega
  have carry (x : Reg) (hx : x ∉ [.x13,.x14,.x15,.x20,.x21,.x22,.x29]) :
      v.getReg x = b.getReg x := by
    simp at hx
    exact (rv x (by simp [scratch,hx])).trans ((qr x (by simp [hx])).trans
      ((pair.regs x (by simp [changed,hx])).trans (rr x (by simp [hx]))))
  have frame (x : Reg) (hx : x ∉ [.x6,.x13,.x14,.x15,.x20,.x21,.x22,.x24,.x29]) :
      v.getReg x = s.getReg x := by
    simp at hx
    exact (carry x (by simp [hx])).trans (rb x (by cases m <;> simp [changes,hx]))
  refine ⟨v, run, ⟨pv, ⟨(frame _ (by decide)).trans ready.ports.mode,
    (frame _ (by decide)).trans ready.ports.input, (frame _ (by decide)).trans ready.ports.len,
    (frame _ (by decide)).trans ready.ports.output, (frame _ (by decide)).trans ready.ports.radix⟩,
    (frame _ (by decide)).trans ready.ends, (frame _ (by decide)).trans ready.digit, ?_,
    (frame _ (by decide)).trans ready.stop, ?_⟩, ?_, ?_⟩
  · rw [step, qr _ (by decide), beforePack _ (by decide), ready.step, BitVec.ofNat_add]
    rfl
  · intro sign
    rw [carry _ (by decide), carry _ (by decide)]
    exact ptr sign
  · intro x hx
    simp [modified] at hx
    exact frame x (by simp [hx])
  · intro a ha
    have far := ha.1
    rw [mv _ (by omega), mq _ (by omega), pair.frame _ (by omega), mr,
      keep_marks eb (index_lt hf hd lessLast.le) a ha]

def total (price : Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => price k + total price (k+1) n

private theorem rounds (i : Fin 9) (ready : Ready m s f (13+i.val) k)
    (hf : f < 412) (h : Hash) (n : Nat) (endAt : k+n = 42) :
    ∃ t, Runs m h s t (total (roundSteps m i) k n) (total (roundCycles m i) k n) n ∧
      Ready m t f (13+i.val) 42 ∧ RegsPreserved modified s t ∧
      ∀ a, Outside m a → t.getMem a = s.getMem a := by
  induction n generalizing s k with
  | zero =>
    rw [Nat.add_zero] at endAt
    subst k
    refine ⟨s, ?_, ready, .refl _ _, fun _ _ => rfl⟩
    intro fuel
    simp [total]
  | succ n ih =>
    obtain ⟨u, su, next, ru, mu⟩ := one i ready hf (by omega) h
    obtain ⟨t, ut, exit, rt, mt⟩ := ih next (by omega)
    refine ⟨t, ?_, exit, fun r hr => (rt r hr).trans (ru r hr), fun a ha => (mt a ha).trans (mu a ha)⟩
    intro fuel
    rw [total, total, Nat.add_comm (roundSteps m i k), ← Nat.add_assoc, su, ut, charge_charge,
      Nat.add_comm 1]

structure Done (m : Mode) (s t : MachineState) (f : Nat) (i : Fin 9) : Prop where
  pc : t.pc = if 13+i.val+1 < 22 then m.chain else m.tailPC
  digit : t.getReg .x9 = BitVec.ofNat 64 (13+i.val+1)
  ptr : Pointers m t (index f (13+i.val+1) 0)
  regs : RegsPreserved modified s t
  lo : t.getMem (endpointAddr (13+i.val)) = t.getReg .x13
  mid : t.getMem (endpointAddr (13+i.val) + 8) = t.getReg .x14
  hi : t.getMem (endpointAddr (13+i.val) + 16) = t.getReg .x15
  frame : ∀ a, Outside m a → a ≠ endpointAddr (13+i.val) → a ≠ endpointAddr (13+i.val) + 8 →
    a ≠ endpointAddr (13+i.val) + 16 → t.getMem a = s.getMem a

def chainSteps (m : Mode) (i : Fin 9) := total (roundSteps m i) 0 42 + (leftCost m + 10)
def chainCycles (m : Mode) (i : Fin 9) := total (roundCycles m i) 0 42 + (leftCost m + 13)

/-- Every fixed answer function yields the stated terminal endpoint
and exact cost for all 42 absorbing rounds and the last mark. -/
theorem run (i : Fin 9) (ready : Ready m s f (13+i.val) 0)
    (hf : f < 412) (h : Hash) :
    ∃ t, Runs m h s t (chainSteps m i) (chainCycles m i) 42 ∧ Done m s t f i := by
  obtain ⟨u, su, exit, ru, mu⟩ := rounds i ready hf h 42 rfl
  have lastStep : last (13+i.val) = 42 := by simp [last]
  rw [← lastStep] at exit
  obtain ⟨t, ut, done⟩ := terminal exit hf (by omega)
  refine ⟨t, ?_, done.pc, done.digit, done.ptr, ?_, done.lo, done.mid, done.hi,
    fun a ha n0 n8 n16 => (done.frame a ha n0 n8 n16).trans (mu a ha)⟩
  · intro fuel
    rw [chainSteps, chainCycles, Nat.add_comm (total (roundSteps m i) 0 42), ← Nat.add_assoc,
      su, ut.execute, evalWithAnswerFn_map, charge_charge, Nat.add_zero]
  · intro r hr
    exact (done.regs _ (by simp [modified] at hr; simp [dirty,hr])).trans (ru _ hr)

end Alias29.U2752.LeafMark.Fold
