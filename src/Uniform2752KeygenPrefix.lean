import Uniform2752KeygenFloor
import HT3LaunchOrderedPrefix2752
import HT3FirstEntry2752
import HT3Descent2752
import EvaluatedExecuteSplit
import Uniform2752BranchLaunch

/-! Exact call counts through the first parent record, for every key and hash.
The counted inductions follow Uniform2752BranchChains and Uniform2752BranchTree.
Reuse the Branch state predicates and their preservation theorems.
The cycle index keeps their arithmetic unchanged. Only steps and calls are
asserted by CSeg. Each chain HASH is charged via its single-block proof,
and coefficient generation and the final record use exact simulation cuts. -/

namespace Alias29.U2752.KeygenFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false

/-- For each hash a single endpoint works for all remaining fuel values. -/
def CSeg (m : Mode) (s : MachineState) (i _j b : Nat)
    (P : MachineState → Prop) : Prop :=
  ∀ h : Hash, ∃ t, P t ∧ PrefixCalls m h s t i b

variable {m : Mode} {s : MachineState}

theorem CSeg.mono {i j b : Nat} {P Q : MachineState → Prop}
    (x : CSeg m s i j b P) (f : ∀ t, P t → Q t) : CSeg m s i j b Q := by
  intro h
  obtain ⟨t, p, a⟩ := x h
  exact ⟨t, f t p, a⟩

theorem CSeg.cast {i j b i' j' b' : Nat} {P : MachineState → Prop}
    (x : CSeg m s i j b P) (hi : i = i') (hj : j = j') (hb : b = b') :
    CSeg m s i' j' b' P := by
  subst hi hj hb
  exact x

theorem CSeg.zero {P : MachineState → Prop} (p : P s) : CSeg m s 0 0 0 P :=
  fun _ => ⟨s, p, fun _ => rfl⟩

theorem CSeg.steps {k c : Nat} {t : MachineState} {P : MachineState → Prop}
    (st : Steps m.image s k c t) (ht : P t) : CSeg m s k c 0 P :=
  fun _ => ⟨t, ht, PrefixCalls.ordinary st⟩

theorem CSeg.trans {i j b i' j' b' : Nat} {P Q : MachineState → Prop}
    (x : CSeg m s i j b P) (y : ∀ t, P t → CSeg m t i' j' b' Q) :
    CSeg m s (i + i') (j + j') (b + b') Q := by
  intro h
  obtain ⟨t, p, a⟩ := x h
  obtain ⟨u, q, d⟩ := y t p h
  exact ⟨u, q, a.trans d⟩

theorem CSeg.steps_then {k c i j b : Nat} {t : MachineState} {P : MachineState → Prop}
    (st : Steps m.image s k c t) (x : CSeg m t i j b P) :
    CSeg m s (k + i) (c + j) b P := by
  intro h
  obtain ⟨u, p, a⟩ := x h
  refine ⟨u, p, ?_⟩
  simpa only [Nat.zero_add] using
    (PrefixCalls.ordinary (m := m) (h := h) st).trans a

theorem CSeg.then_steps {i j b k c : Nat} {P Q : MachineState → Prop}
    (x : CSeg m s i j b P) (st : ∀ t, P t → ∃ u, Steps m.image t k c u ∧ Q u) :
    CSeg m s (i + k) (j + c) b Q := by
  intro h
  obtain ⟨t, p, a⟩ := x h
  obtain ⟨u, d, q⟩ := st t p
  exact ⟨u, q, a.trans (PrefixCalls.ordinary d)⟩

theorem CSeg.call_then {i j b : Nat} {P : MachineState → Prop}
    (hf : fetch m.image s = some (.base .ECALL)) (h0 : s.getReg .x5 = 0#64)
    (hv : hashArgumentsValid s = true) (one : (hashInput s).blocks = 1)
    (tail : ∀ v, CSeg m (writeHash s v) i j b P) :
    CSeg m s (1 + i) (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks + j)
      ((hashInput s).blocks + b) P := by
  intro h
  obtain ⟨t, p, a⟩ := tail (h (hashInput s)) h
  refine ⟨t, p, ?_⟩
  rw [one]
  exact (PrefixCalls.call (m := m) (h := h) hf h0 hv).trans a

private theorem length_calls {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    (Uniform2752.Asked.calls h p).length = Alias29.Contest.calls h p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change (q :: Uniform2752.Asked.calls h (k (h q))).length =
      1 + Alias29.Contest.calls h (k (h q))
    rw [List.length_cons, ih (h q), Nat.add_comm]

/-- Cut at the exact step count and use the length of the ordered query list. -/
theorem CSeg.of_sim {α : Type} {ideal : OracleComp HashSpec α} {k j b : Nat}
    {P : MachineState → α → Prop}
    (run : SimRun m.image s ideal k (fun t a c =>
      P t a ∧ c.steps = k ∧ c.cycles = j ∧ c.blocks = b ∧ c.calls = b)) :
    CSeg m s k j b (fun t => ∃ a, P t a) := by
  have cut : ExecSim (fun e a _ n => n = b ∧ ∃ t, e = ⟨.unfinished, t, j, b⟩ ∧ P t a)
      (Riscv.execute m.image k s) ideal := by
    have eq : ideal >>= pure = ideal := bind_pure ideal
    rw [← eq]
    apply run k le_rfl pure
    rintro t a c ⟨⟨post, hs, hc, hb, hn⟩, -⟩ -
    rw [hs, Nat.sub_self, Riscv.execute]
    exact .pure ⟨hn, t, by simp [Execution.charge, hc, hb], post⟩
  intro h
  obtain ⟨n, t, ev, ht⟩ := cut.eval h
  have cc : Alias29.Contest.calls h (Riscv.execute m.image k s) = b :=
    (Uniform2752.FloorBridge.calls_eq_hashCalls h _).trans ((cut.hashCalls_eq h).trans n)
  have rr : Runs m h s t k j b := by
    intro fuel
    rw [Nat.add_comm, evaluated_execute_split, ev]
    rfl
  refine ⟨t, ⟨evalWithAnswerFn h ideal, ht⟩, ?_⟩
  intro fuel
  have len := congrArg List.length ((HT3.Launch.Group.CallTrace.of_run rr).path fuel)
  simp only [List.length_append, length_calls, cc] at len
  exact len.trans (Nat.add_comm b _)

end Alias29.U2752.KeygenFloor

namespace Alias29.U2752.Counted
open Branch (Chain0 Via0)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery mkQuery_blocks)
open Alias29.U2752.KeygenFloor (CSeg)
open Alias29.U2752.LeafMark
open Alias29.U2752.LeafAll (AtChain OutsideLoop loopRegs prepare instr ordinary calls chain_prices
  instructions residual signed)
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

variable {m : Mode} {s t u : MachineState} {f d k n : Nat}

/-! ### Plain chains (LeafMarkPlain) -/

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

private theorem plain_one (ready : Ready m s f d k) (hf : f < 412) (hd : d < 13)
    (hk : k < last d) :
    CSeg m s (leftCost m + 22) (leftCost m + 24 + ORACLE_QUERY_RISCV_CYCLES) 1 (fun t =>
      Ready m t f d (k+1) ∧ RegsPreserved dirty s t ∧
      ∀ a, Outside m a → t.getMem a = s.getMem a) := by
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
  have tail : ∀ a, CSeg m (writeHash q a) 11 14 0 (fun t =>
      Ready m t f d (k+1) ∧ RegsPreserved dirty s t ∧
      ∀ a, Outside m a → t.getMem a = s.getMem a) := by
    intro a
    obtain ⟨v, qv, pv, step, _, rv, mv⟩ := answer_run pq ports' a
    refine CSeg.steps (m := m) qv ?_
    have carry (x : Reg) (hx : x ∉ scratch) : v.getReg x = b.getReg x := by
      simp [scratch] at hx
      exact (rv x (by simp [scratch, hx])).trans
        ((qr x (by simp [hx])).trans (rr x (by simp [hx])))
    have frame (x : Reg) (hx : x ∉ [.x6,.x13,.x14,.x15,.x20,.x24,.x29]) :
        v.getReg x = s.getReg x := by
      simp at hx
      exact (carry x (by simp [scratch, hx])).trans (rb x (by cases m <;> simp [changes, hx]))
    refine ⟨⟨pv, ⟨(frame _ (by decide)).trans ready.ports.mode,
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
  refine (CSeg.steps_then (m := m) ((wb.trans br).trans rq)
    (CSeg.call_then (m := m) op ports'.mode valid blocks tail)).cast ?_ ?_ ?_
  · omega
  · rw [blocks]; omega
  · rw [blocks]

private theorem plain_rep (ready : Ready m s f d k) (hf : f < 412) (hd : d < 13) (n : Nat)
    (total : k+n = last d) :
    CSeg m s ((leftCost m + 22)*n) ((leftCost m + 24 + ORACLE_QUERY_RISCV_CYCLES)*n) n
      (fun t => Ready m t f d (last d) ∧ RegsPreserved dirty s t ∧
        ∀ a, Outside m a → t.getMem a = s.getMem a) := by
  induction n generalizing s k with
  | zero =>
    rw [Nat.add_zero] at total
    subst k
    exact (CSeg.zero (m := m) ⟨ready, .refl _ _, fun _ _ => rfl⟩).cast (Nat.mul_zero _).symm
      (Nat.mul_zero _).symm rfl
  | succ n ih =>
    refine ((plain_one ready hf hd (by omega)).trans fun u ⟨next, ru, mu⟩ =>
      (ih next (by omega)).mono fun t ⟨exit, rt, mt⟩ =>
        ⟨exit, fun r hr => (rt r hr).trans (ru r hr),
          fun a ha => (mt a ha).trans (mu a ha)⟩).cast ?_ ?_ ?_
    · rw [Nat.mul_succ]; omega
    · rw [Nat.mul_succ]; omega
    · omega

/-- A plain chain (`LeafMark.plain_run`) with exact call count. -/
theorem plainSeg (ready : Ready m s f d 0) (hf : f < 412) (hd : d < 13) :
    CSeg m s ((leftCost m + 22)*last d + (leftCost m + 10))
      ((leftCost m + 24 + ORACLE_QUERY_RISCV_CYCLES)*last d + (leftCost m + 13)) (last d)
      (fun t => Finished m s t f d) :=
  (plain_rep ready hf hd (last d) (Nat.zero_add _)).then_steps fun u ⟨exit, ru, mu⟩ => by
    obtain ⟨t, ut, done⟩ := terminal exit hf (by omega)
    exact ⟨t, ut, done.pc, done.digit, done.ptr, fun r hr => (done.regs r hr).trans (ru r hr),
      done.lo, done.mid, done.hi,
      fun a ha n0 n8 n16 => (done.frame a ha n0 n8 n16).trans (mu a ha)⟩

/-! ### Absorbing chains (LeafFoldRun) -/

private theorem fold_one (i : Fin 9) (ready : Ready m s f (13+i.val) k) (hf : f < 412)
    (hk : k < 42) :
    CSeg m s (Fold.roundSteps m i k) (Fold.roundCycles m i k) 1 (fun t =>
      Ready m t f (13+i.val) (k+1) ∧ RegsPreserved Fold.modified s t ∧
      ∀ a, Outside m a → t.getMem a = s.getMem a) := by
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
  obtain ⟨u, ru, pu, pair⟩ := Fold.select_pair (m := m) i hk pr
    ((beforeRoute _ (by decide)).trans ready.digit) ((beforeRoute _ (by decide)).trans ready.step)
    ((beforeRoute _ (by decide)).trans ready.ports.input)
    ((beforeRoute _ (by decide)).trans ready.ends)
  have beforePack (x : Reg) (hx : x ∉ [.x6,.x15,.x20,.x21,.x22,.x24]) :
      u.getReg x = s.getReg x := by
    simp at hx
    exact (pair.regs x (by simp [Fold.changed,hx])).trans (beforeRoute _ (by simp [hx]))
  have ports : Ports u := ⟨(beforePack _ (by decide)).trans ready.ports.mode,
    (beforePack _ (by decide)).trans ready.ports.input,
    (beforePack _ (by decide)).trans ready.ports.len,
    (beforePack _ (by decide)).trans ready.ports.output,
    (beforePack _ (by decide)).trans ready.ports.radix⟩
  obtain ⟨q, uq, pq, op, ports', valid, query, qr, mq⟩ := header_tree pu ports
  have blocks : (hashInput q).blocks = 1 := by rw [query, mkQuery_blocks]
  have tail : ∀ a, CSeg m (writeHash q a) 11 14 0 (fun t =>
      Ready m t f (13+i.val) (k+1) ∧ RegsPreserved Fold.modified s t ∧
      ∀ a, Outside m a → t.getMem a = s.getMem a) := by
    intro a
    obtain ⟨v, qv, pv, step, _, rv, mv⟩ := answer_run pq ports' a
    refine CSeg.steps (m := m) qv ?_
    have carry (x : Reg) (hx : x ∉ [.x13,.x14,.x15,.x20,.x21,.x22,.x29]) :
        v.getReg x = b.getReg x := by
      simp at hx
      exact (rv x (by simp [scratch,hx])).trans ((qr x (by simp [hx])).trans
        ((pair.regs x (by simp [Fold.changed,hx])).trans (rr x (by simp [hx]))))
    have frame (x : Reg) (hx : x ∉ [.x6,.x13,.x14,.x15,.x20,.x21,.x22,.x24,.x29]) :
        v.getReg x = s.getReg x := by
      simp at hx
      exact (carry x (by simp [hx])).trans (rb x (by cases m <;> simp [changes,hx]))
    refine ⟨⟨pv, ⟨(frame _ (by decide)).trans ready.ports.mode,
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
      simp [Fold.modified] at hx
      exact frame x (by simp [hx])
    · intro a ha
      have far := ha.1
      rw [mv _ (by omega), mq _ (by omega), pair.frame _ (by omega), mr,
        keep eb (index_lt hf hd lessLast.le) a ha]
  refine (CSeg.steps_then (m := m) (((sb.trans br).trans ru).trans uq)
    (CSeg.call_then (m := m) op ports'.mode valid blocks tail)).cast ?_ ?_ ?_
  · unfold Fold.roundSteps; omega
  · rw [blocks]; unfold Fold.roundCycles; omega
  · rw [blocks]

private theorem fold_rounds (i : Fin 9) (ready : Ready m s f (13+i.val) k) (hf : f < 412)
    (n : Nat) (endAt : k+n = 42) :
    CSeg m s (Fold.total (Fold.roundSteps m i) k n) (Fold.total (Fold.roundCycles m i) k n) n
      (fun t => Ready m t f (13+i.val) 42 ∧ RegsPreserved Fold.modified s t ∧
        ∀ a, Outside m a → t.getMem a = s.getMem a) := by
  induction n generalizing s k with
  | zero =>
    rw [Nat.add_zero] at endAt
    subst k
    exact CSeg.zero (m := m) ⟨ready, .refl _ _, fun _ _ => rfl⟩
  | succ n ih =>
    refine ((fold_one i ready hf (by omega)).trans fun u ⟨next, ru, mu⟩ =>
      (ih next (by omega)).mono fun t ⟨exit, rt, mt⟩ =>
        ⟨exit, fun r hr => (rt r hr).trans (ru r hr),
          fun a ha => (mt a ha).trans (mu a ha)⟩).cast ?_ ?_ ?_
    · rw [Fold.total.eq_2]
    · rw [Fold.total.eq_2]
    · omega

/-- An absorbing chain (`LeafMark.Fold.run`) with exact call count. -/
theorem foldSeg (i : Fin 9) (ready : Ready m s f (13+i.val) 0) (hf : f < 412) :
    CSeg m s (Fold.chainSteps m i) (Fold.chainCycles m i) 42 (fun t => Fold.Done m s t f i) := by
  have lastStep : last (13+i.val) = 42 := by simp [last]
  rw [Fold.chainSteps, Fold.chainCycles]
  exact (fold_rounds i ready hf 42 rfl).then_steps (k := leftCost m + 10) (c := leftCost m + 13)
    fun u ⟨exit, ru, mu⟩ => by
    rw [← lastStep] at exit
    obtain ⟨t, ut, done⟩ := terminal exit hf (by omega)
    exact ⟨t, ut, done.pc, done.digit, done.ptr,
      fun r hr => (done.regs _ (by simp [Fold.modified] at hr; simp [dirty,hr])).trans (ru _ hr),
      done.lo, done.mid, done.hi,
      fun a ha n0 n8 n16 => (done.frame a ha n0 n8 n16).trans (mu a ha)⟩

/-! ### Any of the 22 chains (LeafFoldChains) -/

/-- `LeafMark.chain_run` with exact call count. -/
theorem chainSeg (d : Fin 22) (ready : Ready m s f d.val 0) (hf : f < 412) :
    CSeg m s (chainPrice m d).1
      ((chainPrice m d).2 + last d.val * ORACLE_QUERY_RISCV_CYCLES) (last d.val)
      (fun t => Complete m s t f d.val) := by
  unfold chainPrice
  split
  · rename_i small
    have run := plainSeg ready hf small
    rw [Nat.add_mul (leftCost m + 24) ORACLE_QUERY_RISCV_CYCLES,
      Nat.mul_comm ORACLE_QUERY_RISCV_CYCLES,
      Nat.add_right_comm ((leftCost m + 24)*last d.val)] at run
    exact run.mono fun t done => ⟨done.pc, done.digit, done.ptr,
      fun r hr => done.regs r (by simp [Fold.modified] at hr; simp [dirty,hr]),
      done.lo, done.mid, done.hi, done.frame⟩
  · rename_i large
    let i : Fin 9 := ⟨d.val-13, by omega⟩
    have eq : 13+i.val = d.val := by unfold i; simp; omega
    have start : Ready m s f (13+i.val) 0 := eq.symm ▸ ready
    have run : CSeg m s (Fold.chainSteps m i) (Fold.chainCycles m i) 42
        (fun t => Complete m s t f d.val) := (foldSeg i start hf).mono fun t done => by
      rw [← eq]
      exact ⟨done.pc, done.digit, done.ptr, done.regs, done.lo, done.mid, done.hi, done.frame⟩
    have last42 : last d.val = 42 := by unfold last; split <;> omega
    rw [last42]
    obtain ⟨a,b,c,e⟩ := Fold.exact_price i
    cases m with
    | keygen => rw [a,b] at run; exact run
    | sign => rw [c,e] at run; exact run

/-! ### Horner setup and the chain loop (LeafAllChain, LeafAllLoop) -/

/-- `LeafAll.one` counts one chain after Horner setup. -/
theorem chainOne (cur : AtChain m s f k d) (hd : d < 22) (hf : f < 412) (pos : 0 < k)
    (bound : k ≤ 25) :
    CSeg m s ((22+46*k) + instr m d)
      ((25+67*k) + (ordinary m d + calls d * ORACLE_QUERY_RISCV_CYCLES)) (calls d)
      (fun u => ∃ t, Chain0 m s u f k d t) := by
  obtain ⟨t, setup, out, ready⟩ := prepare cur hd pos bound
  rw [instr, ordinary, dif_pos hd, dif_pos hd]
  refine CSeg.steps_then (m := m) setup ((chainSeg ⟨d,hd⟩ ready hf).mono fun u done => ?_)
  have r : RegsPreserved loopRegs s u := out.regs.trans done.regs (by decide) (by decide)
  exact ⟨t, cur, setup, out, ready, done, done.pc, ⟨(r _ (by decide)).trans cur.ports.mode,
    (r _ (by decide)).trans cur.ports.input, (r _ (by decide)).trans cur.ports.len,
    (r _ (by decide)).trans cur.ports.output, (r _ (by decide)).trans cur.ports.radix⟩,
    (r _ (by decide)).trans cur.top, (r _ (by decide)).trans cur.ends, done.digit, done.ptr⟩

private theorem walk (cur : AtChain m s f k d) (hf : f < 412) (pos : 0 < k) (bound : k ≤ 25)
    (n : Nat) (stop : d+n = 22) :
    CSeg m s (LeafAll.chainSteps m k d n) (LeafAll.chainCycles m k d n) (Fold.total calls d n)
      (fun t => Via0 m f k d s t ∧ AtChain m t f k 22) := by
  induction n generalizing s d with
  | zero =>
    rw [Nat.add_zero] at stop
    subst d
    exact (CSeg.zero (m := m) ⟨.endAt _, cur⟩).cast
      (by simp [LeafAll.chainSteps, Fold.total]) (by simp [LeafAll.chainCycles, Fold.total])
      (by simp [Fold.total])
  | succ n ih =>
    have hd : d < 22 := by omega
    refine ((chainOne cur hd hf pos bound).trans fun u ⟨v, step⟩ =>
      (ih step.next (by omega)).mono fun t ⟨path, exit⟩ => ⟨.next hd step path, exit⟩).cast
      ?_ ?_ ?_
    · rw [LeafAll.chainSteps, LeafAll.chainSteps, Fold.total.eq_2, Nat.mul_succ]
      omega
    · rw [LeafAll.chainCycles, LeafAll.chainCycles, Fold.total.eq_2, Fold.total.eq_2,
        Nat.mul_succ, Nat.add_mul _ _ ORACLE_QUERY_RISCV_CYCLES]
      omega
    · rw [Fold.total.eq_2]

/-- `LeafAll.all_chains` counts 923 calls over 22 chains. -/
theorem allChainsSeg (cur : AtChain m s f k 0) (hf : f < 412) (pos : 0 < k) (bound : k ≤ 25) :
    CSeg m s ((22+46*k)*22 + instructions m)
      ((25+67*k)*22 + residual m + 923*ORACLE_QUERY_RISCV_CYCLES) 923
      (fun t => Via0 m f k 0 s t ∧ AtChain m t f k 22) := by
  have run := walk cur hf pos bound 22 (Nat.zero_add 22)
  obtain ⟨a,b,c⟩ := chain_prices m
  rw [LeafAll.chainSteps, LeafAll.chainCycles, a, b, c] at run
  exact run

end Alias29.U2752.Counted

namespace Alias29.U2752.Counted
open Branch (Via0 Outcome0 Finished0 Group0 Part0 Groups0 Returned0)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.KeygenFloor (CSeg)
open Alias29.U2752.LeafMark
open Alias29.U2752.LeafAll (AtChain Entry OutsideLeaf leafRegs leafSteps leafCycles digits
  digit_range afterPC OutsideLeaves ordinarySteps ordinaryCycles extra groupSteps groupCycles
  groupCalls groupRegs CoeffEntry Converted convert prologue prf_at OutsideGroups partSteps
  partCycles partBlocks treeSteps treeCycles tree_prices)
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

variable {m : Mode} {s t : MachineState} {g j : Nat} {seed : BitVec 128}

/-! ### One leaf (LeafAllRun) -/

private theorem separate {f : Nat} (hf : f < 412) {p : Word} (far : OutsideLeaf m f p)
    (i : Nat) (hi : i < 9) : p ≠ triples f + BitVec.ofNat 64 (8*i) := by
  have out := far.2
  apply ne_of_apply_ne BitVec.toNat
  rw [BitVec.toNat_add, LeafMark.triples_nat hf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (show 8*i < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- `LeafAll.run` counts 923 calls per leaf. -/
theorem leafSeg (e : Entry m s g j) (hj : j < LeafMark.size g) :
    CSeg m s (leafSteps m g j) (leafCycles m g j) 923 (fun t => Outcome0 m s t g j) := by
  have hf : 12*g+j < 412 := by unfold LeafMark.size at hj; omega
  obtain ⟨u, seed, pc, digit, ends, ptr, regs, mem⟩ := leaf_start m e.pc e.leaf
  have first : AtChain m u (12*g+j) (digits g) 0 := by
    refine ⟨pc, ⟨?_,?_,?_,?_,?_⟩, ?_, ends, digit, ptr⟩
    · exact (regs _ (by cases m <;> decide)).trans e.ports.mode
    · exact (regs _ (by cases m <;> decide)).trans e.ports.input
    · exact (regs _ (by cases m <;> decide)).trans e.ports.len
    · exact (regs _ (by cases m <;> decide)).trans e.ports.output
    · exact (regs _ (by cases m <;> decide)).trans e.ports.radix
    · exact (regs _ (by cases m <;> decide)).trans e.top
  refine (CSeg.steps_then (m := m) seed ((allChainsSeg first hf (digit_range g).1
    (digit_range g).2).then_steps (k := exitCost g j) (c := exitCost g j)
      fun v ⟨path, exit⟩ => ?_)).cast (by unfold leafSteps; omega) (by unfold leafCycles; omega) rfl
  have kept : RegsPreserved (.x28 :: LeafAll.loopRegs) s v :=
    regs.trans path.regs (by cases m <;> decide) (by decide)
  obtain ⟨t, finish, out⟩ := dispatch (m := m) exit.pc exit.ends hj
    ((kept _ (by decide)).trans e.dst) ((kept _ (by decide)).trans e.leaf)
    ((kept _ (by decide)).trans e.count) ((kept _ (by decide)).trans e.offset)
  refine ⟨t, finish, e, ?_, kept.trans out.regs (by decide) (by decide), ?_, u, v, path, out⟩
  · rw [out.pc, kept .x1 (by decide)]
  · intro p hp
    exact (out.output.frame p (separate hf hp)).trans ((path.frame p hp.1).trans (mem p))

private theorem last_leaf (q : Outcome0 m s t g j) (last : j+1 = LeafMark.size g) :
    Finished0 m s t g j := by
  obtain ⟨_,_,_,out⟩ := q.trace
  have eq : 12*g+LeafMark.size g = 12*g+j+1 := by omega
  refine ⟨q.pc.trans (if_neg (by omega)), by rw [eq, out.dst], by rw [eq, out.leaf],
    q.ports, q.regs, ?_⟩
  intro p hp
  apply q.frame p
  exact ⟨hp.1, by rw [← eq]; exact hp.2⟩

private theorem combine {u : MachineState} (q : Outcome0 m s u g j) (hj : j < LeafMark.size g)
    (r : Finished0 m u t g (j+1)) : Finished0 m s t g j := by
  refine ⟨by rw [r.pc, q.regs .x1 (by decide)], r.dst, r.leaf, r.ports,
    fun x hx => (r.regs x hx).trans (q.regs x hx), ?_⟩
  intro p hp
  have far := hp.2
  exact (r.frame p ⟨hp.1, by omega⟩).trans (q.frame p ⟨hp.1, by omega⟩)

/-- `LeafAll.leaves` with exact call count. -/
theorem leavesSeg (n : Nat) (cur : Entry m s g j) (stop : j+(n+1) = LeafMark.size g) :
    CSeg m s (ordinarySteps m g * (n+1) + extra g)
      (ordinaryCycles m g * (n+1) + extra g) (923*(n+1)) (fun t => Finished0 m s t g j) := by
  induction n generalizing s j with
  | zero =>
    have tailCost : exitCost g j = 22 + extra g := by
      rw [exitCost, if_neg (show ¬j+1 < LeafMark.size g by omega), extra]
      split <;> rfl
    refine ((leafSeg cur (by omega)).mono fun t q => last_leaf q stop).cast ?_ ?_ rfl
    · rw [leafSteps, tailCost, ordinarySteps, Nat.mul_one]
      exact (Nat.add_assoc _ _ _).symm
    · rw [leafCycles, tailCost, ordinaryCycles, Nat.mul_one]
      exact (Nat.add_assoc _ _ _).symm
  | succ n ih =>
    have more : j+1 < LeafMark.size g := by omega
    have a : leafSteps m g j = ordinarySteps m g := by
      rw [leafSteps, exitCost, if_pos more]; rfl
    have b : leafCycles m g j = ordinaryCycles m g := by
      rw [leafCycles, exitCost, if_pos more]; rfl
    refine ((leafSeg cur (by omega)).trans fun u q =>
      (ih (q.next_leaf more) (by omega)).mono fun t r => combine q (by omega) r).cast ?_ ?_ ?_
    · rw [a, Nat.mul_succ _ (n+1)]
      omega
    · rw [b, Nat.mul_succ _ (n+1)]
      omega
    · omega

/-! ### One group (LeafAllGroup, LeafGroupFrame) -/

/-- `LeafAll.group` with exact call count. -/
theorem groupSeg (entry : CoeffEntry m s g) (hg : g < 35) :
    CSeg m s (groupSteps m g) (groupCycles m g) (groupCalls g)
      (fun t => Group0 m s t g) := by
  obtain ⟨u, setup, q⟩ := convert entry
  have pos : 0 < LeafMark.size g := by unfold LeafMark.size; omega
  have count : LeafMark.size g - 1 + 1 = LeafMark.size g := by omega
  have path := leavesSeg (LeafMark.size g - 1) q.first (by omega)
  rw [count] at path
  exact CSeg.steps_then (m := m) setup (path.mono fun t finish =>
    ⟨by rw [finish.pc, q.regs .x1 (by decide)], finish.dst, finish.leaf, finish.ports,
      q.regs.trans finish.regs (by decide) (by decide),
      fun p ha hb => (finish.frame p hb).trans (q.frame p ha), u, q, finish⟩)

/-! ### PRF and group, and the group loop (LeafTreeTrace, LeafTreeRun) -/

/-- `LeafAll.part` counts the PRF calls before the group and the calls within it. -/
theorem partSeg (ready : TreeLeaf.Ready (prologue m) s g) (hg : g < 35)
    (sk : TreeLeaf.Seed s seed) :
    CSeg m s (partSteps m g) (partCycles m g) (partBlocks g)
      (fun t => ∃ u, Part0 m seed g s u t) := by
  have prf := CSeg.of_sim (m := m) (P := fun u as => TreeLeaf.Coefficients (prologue m) u g as ∧
      TreeLeaf.Preserved s u g)
    ((TreeLeaf.run_group (prf_at m) ready hg sk).conseq le_rfl fun _ _ _ ⟨c, p, e⟩ _ => by
      subst e; exact ⟨⟨c, p⟩, rfl, rfl, rfl, rfl⟩)
  exact prf.trans fun u ⟨as, entry, kept⟩ =>
    (groupSeg (CoeffEntry.of_prf entry) hg).mono fun t r => ⟨u, hg, ready, sk, ⟨as, entry⟩, kept, r⟩

private theorem groupsSeg (ready : TreeLeaf.Ready (prologue m) s g)
    (sk : TreeLeaf.Seed s seed) (n : Nat) (stop : g+n = 34) :
    CSeg m s (Fold.total (partSteps m) g (n+1))
      (Fold.total (partCycles m) g (n+1)) (Fold.total partBlocks g (n+1))
      (fun t => Groups0 m seed g s t) := by
  induction n generalizing s g with
  | zero =>
    rw [Nat.add_zero] at stop
    subst g
    exact ((partSeg ready (by decide) sk).mono fun t ⟨_, q⟩ => .last q).cast
      (by rw [Fold.total.eq_2, Fold.total.eq_1, Nat.add_zero])
      (by rw [Fold.total.eq_2, Fold.total.eq_1, Nat.add_zero])
      (by rw [Fold.total.eq_2, Fold.total.eq_1, Nat.add_zero])
  | succ n ih =>
    have more : g < 34 := by omega
    refine ((partSeg ready (by omega) sk).trans fun v ⟨_, q⟩ => ?_).cast
      (Fold.total.eq_2 _ _ _).symm (Fold.total.eq_2 _ _ _).symm (Fold.total.eq_2 _ _ _).symm
    obtain ⟨r, k⟩ := q.next more
    exact (ih r k (by omega)).mono fun t path => .next more q path

/-- `LeafAll.tree` counts 447 coefficient calls and 412 groups of 923 leaf calls. -/
theorem treeSeg (m : Mode) (pc : s.pc = prologue m) (index : s.getReg .x11 = 0)
    (key : s.getMem 24 ++ s.getMem 16 = seed) :
    CSeg m s (treeSteps m) (treeCycles m) 380723 (fun t => Returned0 m s t) := by
  obtain ⟨u, setup, ready, regs, mem⟩ := TreeLeaf.start (prf_at m) pc index
  have sk : TreeLeaf.Seed u seed := TreeLeaf.Seed.of_words
    (by rw [mem _ (by decide), mem _ (by decide), key])
  obtain ⟨a,b,c⟩ := tree_prices m
  refine (CSeg.steps_then (m := m) setup ((groupsSeg ready sk 34 rfl).mono fun t path => ?_)).cast a b c
  obtain ⟨link, stack, ret, dst, leaf⟩ := path.control
  rw [regs .x1 (by decide)] at ret
  refine ⟨ret, link.trans (regs _ (by decide)), stack.trans (regs _ (by decide)), dst, leaf, ?_⟩
  intro p hp
  exact (path.frame p hp).trans (mem p (by rintro rfl; exact hp.2.2.1 rfl))

end Alias29.U2752.Counted

namespace Alias29.U2752.KeygenFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)

/-- The loader, leaf tree and first parent fit within the available fuel. -/
theorem keygen_prefix (h : Hash) (sk : SecretKey) :
    ∃ w i, i ≤ CYCLE_LIMIT ∧ PrefixCalls .keygen h (start sk) w i 380724 := by
  obtain ⟨t0, t, entry, inv, out, _, _, zero⟩ :=
    TopCall.keygen_leaves Signer.image Verifier.image sk
  obtain ⟨v, ret, pv⟩ := Counted.treeSeg .keygen out.pc zero (out.seed inv.key) h
  have pc : v.pc = LeafAll.caller .keygen + 0x10 := by
    rw [ret.pc, out.ra]
    rfl
  obtain ⟨i, j, hi, _, run⟩ :=
    HT3.FirstEntry.exact_run_index TopCall.keygen pc TopHash.keygen HT3.Frames.keygen_firstTip
  have last := CSeg.of_sim (m := .keygen) (s := v) (k := i) (j := j) (b := 1)
    (P := fun _ _ => True) (run.conseq le_rfl fun _ _ _ ⟨_, e⟩ _ => by
      subst e
      exact ⟨trivial, rfl, rfl, rfl, rfl⟩)
  obtain ⟨w, _, pw⟩ := last h
  have first : PrefixCalls .keygen h (start sk) t 12 0 := PrefixCalls.ordinary entry
  refine ⟨w, 12 + 29215287 + i, ?_, (first.trans pv).trans pw⟩
  exact (Nat.add_le_add_left hi (12 + 29215287)).trans (by decide)

/-- Unconditional keygen call floor for the concrete submission. -/
theorem hkg : ∀ h sk, 380724 ≤ Alias29.Contest.calls h
    (Alias29.Contest.machinePrograms images2752 .keygen sk) :=
  hkg_of_prefix keygen_prefix

end Alias29.U2752.KeygenFloor
