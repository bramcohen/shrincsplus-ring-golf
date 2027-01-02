import Uniform2752BranchSeg
import LeafAllLoop

/-!
# Per-branch HT3 chains

The `Seg` (per-branch) counterparts of the `Runs` lemmas for the HT3 chains in `LeafMarkPlain`,
`LeafFoldRun`, `LeafFoldChains`, `LeafAllChain` and `LeafAllLoop`. Every invariant there that is
free of the answer function is kept, with the same costs. Each `Runs` field (a chain's value under
one `h`) is dropped: `Chain0` is `LeafAll.Chain` without `body`, and `Via0` is `LeafAll.Via` over
`Chain0`.

* `plainSeg`, `foldSeg`, `chainSeg`: one plain chain, one absorbing chain, any of the 22 chains.
* `chainOne`: Horner setup and one chain.
* `allChainsSeg`: all 22 chains of one leaf, 923 blocks.
-/
set_option autoImplicit false

namespace Alias29.U2752.Branch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery mkQuery_blocks)
open Alias29.U2752.KeygenPath (Seg)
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
    Seg m.image s (leftCost m + 22) (leftCost m + 24 + ORACLE_QUERY_RISCV_CYCLES) 1 (fun t =>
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
  have tail : ∀ a, Seg m.image (writeHash q a) 11 14 0 (fun t =>
      Ready m t f d (k+1) ∧ RegsPreserved dirty s t ∧
      ∀ a, Outside m a → t.getMem a = s.getMem a) := by
    intro a
    obtain ⟨v, qv, pv, step, _, rv, mv⟩ := answer_run pq ports' a
    refine Seg.steps qv ?_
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
  refine (Seg.steps_then ((wb.trans br).trans rq)
    (Seg.call_then op ports'.mode valid tail)).cast ?_ ?_ ?_
  · omega
  · rw [blocks]; omega
  · rw [blocks]

private theorem plain_rep (ready : Ready m s f d k) (hf : f < 412) (hd : d < 13) (n : Nat)
    (total : k+n = last d) :
    Seg m.image s ((leftCost m + 22)*n) ((leftCost m + 24 + ORACLE_QUERY_RISCV_CYCLES)*n) n
      (fun t => Ready m t f d (last d) ∧ RegsPreserved dirty s t ∧
        ∀ a, Outside m a → t.getMem a = s.getMem a) := by
  induction n generalizing s k with
  | zero =>
    rw [Nat.add_zero] at total
    subst k
    exact (Seg.zero ⟨ready, .refl _ _, fun _ _ => rfl⟩).cast (Nat.mul_zero _).symm
      (Nat.mul_zero _).symm rfl
  | succ n ih =>
    refine ((plain_one ready hf hd (by omega)).trans fun u ⟨next, ru, mu⟩ =>
      (ih next (by omega)).mono fun t ⟨exit, rt, mt⟩ =>
        ⟨exit, fun r hr => (rt r hr).trans (ru r hr),
          fun a ha => (mt a ha).trans (mu a ha)⟩).cast ?_ ?_ ?_
    · rw [Nat.mul_succ]; omega
    · rw [Nat.mul_succ]; omega
    · omega

/-- A plain chain (`LeafMark.plain_run`), per branch. -/
theorem plainSeg (ready : Ready m s f d 0) (hf : f < 412) (hd : d < 13) :
    Seg m.image s ((leftCost m + 22)*last d + (leftCost m + 10))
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
    Seg m.image s (Fold.roundSteps m i k) (Fold.roundCycles m i k) 1 (fun t =>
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
  have tail : ∀ a, Seg m.image (writeHash q a) 11 14 0 (fun t =>
      Ready m t f (13+i.val) (k+1) ∧ RegsPreserved Fold.modified s t ∧
      ∀ a, Outside m a → t.getMem a = s.getMem a) := by
    intro a
    obtain ⟨v, qv, pv, step, _, rv, mv⟩ := answer_run pq ports' a
    refine Seg.steps qv ?_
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
  refine (Seg.steps_then (((sb.trans br).trans ru).trans uq)
    (Seg.call_then op ports'.mode valid tail)).cast ?_ ?_ ?_
  · unfold Fold.roundSteps; omega
  · rw [blocks]; unfold Fold.roundCycles; omega
  · rw [blocks]

private theorem fold_rounds (i : Fin 9) (ready : Ready m s f (13+i.val) k) (hf : f < 412)
    (n : Nat) (endAt : k+n = 42) :
    Seg m.image s (Fold.total (Fold.roundSteps m i) k n) (Fold.total (Fold.roundCycles m i) k n) n
      (fun t => Ready m t f (13+i.val) 42 ∧ RegsPreserved Fold.modified s t ∧
        ∀ a, Outside m a → t.getMem a = s.getMem a) := by
  induction n generalizing s k with
  | zero =>
    rw [Nat.add_zero] at endAt
    subst k
    exact Seg.zero ⟨ready, .refl _ _, fun _ _ => rfl⟩
  | succ n ih =>
    refine ((fold_one i ready hf (by omega)).trans fun u ⟨next, ru, mu⟩ =>
      (ih next (by omega)).mono fun t ⟨exit, rt, mt⟩ =>
        ⟨exit, fun r hr => (rt r hr).trans (ru r hr),
          fun a ha => (mt a ha).trans (mu a ha)⟩).cast ?_ ?_ ?_
    · rw [Fold.total.eq_2]
    · rw [Fold.total.eq_2]
    · omega

/-- An absorbing chain (`LeafMark.Fold.run`), per branch. -/
theorem foldSeg (i : Fin 9) (ready : Ready m s f (13+i.val) 0) (hf : f < 412) :
    Seg m.image s (Fold.chainSteps m i) (Fold.chainCycles m i) 42 (fun t => Fold.Done m s t f i) := by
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

/-- `LeafMark.chain_run`, per branch. -/
theorem chainSeg (d : Fin 22) (ready : Ready m s f d.val 0) (hf : f < 412) :
    Seg m.image s (chainPrice m d).1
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
    have run : Seg m.image s (Fold.chainSteps m i) (Fold.chainCycles m i) 42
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

/-- `LeafAll.Chain` without the value field `body`. -/
structure Chain0 (m : Mode) (s u : MachineState) (f k d : Nat) (t : MachineState) : Prop where
  pre : AtChain m s f k d
  setupRun : Steps m.image s (22+46*k) (25+67*k) t
  setup : LeafPoly.ChainExit s t (signed m) k
  ready : Ready m t f d 0
  result : Complete m t u f d
  next : AtChain m u f k (d+1)

theorem Chain0.regs {v : MachineState} (q : Chain0 m s u f k d v) : RegsPreserved loopRegs s u :=
  q.setup.regs.trans q.result.regs (by decide) (by decide)

theorem Chain0.frame {v : MachineState} (q : Chain0 m s u f k d v) (p : Word) (hp : Outside m p)
    (n0 : p ≠ endpointAddr d) (n8 : p ≠ endpointAddr d + 8)
    (n16 : p ≠ endpointAddr d + 16) : u.getMem p = s.getMem p := by
  have far := hp.1
  exact (q.result.frame p hp n0 n8 n16).trans
    (q.setup.frame p (by unfold LeafPoly.OutsidePacket; omega))

private theorem end_nat (hd : d < 22) (p : Word) (hp : p.toNat ≤ 16) :
    (endpointAddr d + p).toNat = 0x6000 + 24*d + p.toNat := by
  rw [BitVec.toNat_add, endpoint_nat hd, Nat.mod_eq_of_lt (by omega)]

theorem Chain0.keep {v : MachineState} (q : Chain0 m s u f k d v) (hd : d < 22) (p : Word)
    (hp : Outside m p) (far : p.toNat < 0x6000 + 24*d ∨ 0x6210 ≤ p.toNat) :
    u.getMem p = s.getMem p := by
  have a := endpoint_nat hd
  have b := end_nat hd 8 (by decide)
  have c := end_nat hd 16 (by decide)
  rw [show (8 : Word).toNat = 8 from rfl] at b
  rw [show (16 : Word).toNat = 16 from rfl] at c
  exact q.frame p hp (ne_of_apply_ne BitVec.toNat (by omega))
    (ne_of_apply_ne BitVec.toNat (by omega)) (ne_of_apply_ne BitVec.toNat (by omega))

/-- `LeafAll.one`, per branch: Horner setup and one chain. -/
theorem chainOne (cur : AtChain m s f k d) (hd : d < 22) (hf : f < 412) (pos : 0 < k)
    (bound : k ≤ 25) :
    Seg m.image s ((22+46*k) + instr m d)
      ((25+67*k) + (ordinary m d + calls d * ORACLE_QUERY_RISCV_CYCLES)) (calls d)
      (fun u => ∃ t, Chain0 m s u f k d t) := by
  obtain ⟨t, setup, out, ready⟩ := prepare cur hd pos bound
  rw [instr, ordinary, dif_pos hd, dif_pos hd]
  refine Seg.steps_then setup ((chainSeg ⟨d,hd⟩ ready hf).mono fun u done => ?_)
  have r : RegsPreserved loopRegs s u := out.regs.trans done.regs (by decide) (by decide)
  exact ⟨t, cur, setup, out, ready, done, done.pc, ⟨(r _ (by decide)).trans cur.ports.mode,
    (r _ (by decide)).trans cur.ports.input, (r _ (by decide)).trans cur.ports.len,
    (r _ (by decide)).trans cur.ports.output, (r _ (by decide)).trans cur.ports.radix⟩,
    (r _ (by decide)).trans cur.top, (r _ (by decide)).trans cur.ends, done.digit, done.ptr⟩

/-- `LeafAll.Via` over `Chain0`. -/
inductive Via0 (m : Mode) (f k : Nat) : Nat → MachineState → MachineState → Prop
  | endAt (t : MachineState) : Via0 m f k 22 t t
  | next {d : Nat} {s u t v : MachineState} (hd : d < 22) (step : Chain0 m s u f k d v)
      (tail : Via0 m f k (d+1) u t) : Via0 m f k d s t

theorem Via0.keep (path : Via0 m f k d s t) (p : Word) (hp : Outside m p)
    (far : p.toNat < 0x6000 + 24*d ∨ 0x6210 ≤ p.toNat) :
    t.getMem p = s.getMem p := by
  induction path with
  | endAt => rfl
  | next hd q _ ih => exact (ih (by omega)).trans (q.keep hd p hp far)

theorem Via0.frame (path : Via0 m f k d s t) (p : Word) (hp : OutsideLoop m p) :
    t.getMem p = s.getMem p := by
  have far := hp.2
  exact path.keep p hp.1 (by omega)

theorem Via0.regs (path : Via0 m f k d s t) : RegsPreserved loopRegs s t := by
  induction path with
  | endAt => exact .refl _ _
  | next _ q _ ih => exact fun r hr => (ih r hr).trans (q.regs r hr)

private theorem walk (cur : AtChain m s f k d) (hf : f < 412) (pos : 0 < k) (bound : k ≤ 25)
    (n : Nat) (stop : d+n = 22) :
    Seg m.image s (LeafAll.chainSteps m k d n) (LeafAll.chainCycles m k d n) (Fold.total calls d n)
      (fun t => Via0 m f k d s t ∧ AtChain m t f k 22) := by
  induction n generalizing s d with
  | zero =>
    rw [Nat.add_zero] at stop
    subst d
    exact (Seg.zero ⟨.endAt _, cur⟩).cast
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

/-- `LeafAll.all_chains`, per branch: all 22 chains, 923 blocks. -/
theorem allChainsSeg (cur : AtChain m s f k 0) (hf : f < 412) (pos : 0 < k) (bound : k ≤ 25) :
    Seg m.image s ((22+46*k)*22 + instructions m)
      ((25+67*k)*22 + residual m + 923*ORACLE_QUERY_RISCV_CYCLES) 923
      (fun t => Via0 m f k 0 s t ∧ AtChain m t f k 22) := by
  have run := walk cur hf pos bound 22 (Nat.zero_add 22)
  obtain ⟨a,b,c⟩ := chain_prices m
  rw [LeafAll.chainSteps, LeafAll.chainCycles, a, b, c] at run
  exact run

end Alias29.U2752.Branch
