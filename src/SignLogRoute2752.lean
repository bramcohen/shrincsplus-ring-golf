import SignLogCapLive2752
import SignLogHistory2752
import SignGateRoute

/-!
The signer scan route on `SignerLog.image`: main's `Ready.call`, `Ready.parse`, `target_run` and
`Ready.route` (`SignGateHash`, `SignGateTarget`, `SignGateRoute`), which name the old image, restated
on the redesign image `im`.

* `body_at'`: the 80 words from `0x1238` (copy, salt packet, digest gate, target computation, test
  and exit) are installed on `im` unchanged (`CodeAt` by `decide`).
* `call`, `parse`, `target_run`, `route`: the same statements on `im`. From `Ready` and `TargetReady`
  the scan HASH, the digest parse, the token computation and both comparisons reach a state `t` with
  `t.pc = nextPC 0x1358 mark a` (`0x1364` unmatched, `0x1360` matched), `Frame s t`, and the reply
  memory. This discharges the scan hypothesis of `history'` and `skip_none'`.

The private helpers of `SignGateTarget` (`slot`, `idx`, `addr`, `load`, `tagAddr`, `computed`) are
copied verbatim, with `load_step` on `im`.
-/
set_option autoImplicit false

namespace Alias29.U2752.Signer.Scan.Log
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Alias29.Contest.SaltWire Alias29.Contest.SaltWire.Machine
open Alias29.Contest.SaltWire.Machine.Example (scanCode)
open Alias29.Images
open Alias29.U2754.Digest (limbs chunks base p)
open DigestGate (v z combine ticks nextPC)
open Uniform2752.Digest (Mark good)
open Alias29.U2752.SignerLog.History (im)
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

private def body :=
  0x000c8913 :: (scanCode ++ DigestGate.block ++ targetCode ++ DigestGate.test ++ exitCode)

theorem body_at' : CodeAt im 0x1238 body := by
  exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem copy_at' : CodeAt im 0x1238 [0x000c8913] := CodeAt.sub body_at' 0 1 (by decide)
theorem salt_at' : CodeAt im 0x123c scanCode := CodeAt.sub body_at' 1 12 (by decide)
theorem gate_at' : CodeAt im 0x126c DigestGate.block := CodeAt.sub body_at' 13 36 (by decide)
theorem target_at' : CodeAt im 0x12fc targetCode := CodeAt.sub body_at' 49 23 (by decide)
theorem test_at' : CodeAt im 0x1358 DigestGate.test := CodeAt.sub body_at' 72 2 (by decide)

variable {s t entry : MachineState} {i : Nat} {h : Hash} {mark : Mark}

theorem call (ready : Alias29.U2752.SignerLog.Cap.Ready entry h i s) :
    Call im s (atHash s) 12 12 (Alias29.Contest.SaltWire.index entry h i) := by
  have first : fetch im s = some (.base (.ADDI .x18 .x25 0)) :=
    (CodeAt.fetch_at copy_at' 0 _ rfl s ready.pc).trans rfl
  have pc : (copied s).pc = 0x123c := congrArg (· + 4) ready.pc
  have count : Counter (copied s) (h (seed entry)) i := by
    refine ⟨ready.lo, ready.hi, ?_⟩
    change s.getReg .x25 + 0#64 = _
    rw [BitVec.add_zero, ready.ix]
  have words : Packet entry (atHash s) 3 (low (copied s)) (high (copied s)) :=
    ⟨⟨ready.header.first, ready.header.m0, ready.header.m1, ready.header.m2,
      ready.header.m3, ready.header.pad⟩, rfl, rfl⟩
  have run := scan_call (symRun_sound prepare salt_at' (copied s) pc True.intro)
    ⟨symRun_ecall prepare salt_at' (copied s) True.intro rfl, rfl, rfl, rfl, rfl⟩ count words
  exact ⟨.step first rfl run.prep, run.atHash, run.one, run.dst⟩

/-- The 36 ordinary instructions after the hash need 54 cycles. -/
theorem parse (ready : Alias29.U2752.SignerLog.Cap.Ready entry h i s) (a : BitVec 256) :
    Steps im (reply s a) 36 54 (parsed s a) ∧
    (parsed s a).pc = 0x12fc ∧ DigestGate.Parsed a (parsed s a) ∧
    Frame s (parsed s a) := by
  have pc : (reply s a).pc = 0x126c := rfl
  have atGate : CodeAt im (reply s a).pc DigestGate.block := by rw [pc]; exact gate_at'
  have data : readBuffer (reply s a) 4160 32 = a :=
    (Pack.read_iff _ 4160 4 a (by decide) (by decide)).mpr ((call ready).answer a)
  obtain ⟨run,_,out,_,regs,mem⟩ := DigestGate.full atGate rfl data
  have kept := reply_frame s a
  refine ⟨run, rfl, out, ⟨?_, fun p hp => (mem p).trans (kept.mem p hp)⟩⟩
  intro r hr
  apply (regs r ?_).trans (kept.regs r hr)
  cases r <;> first | decide | exact absurd hr (by decide)

private def slot (i base offset first second : Word) : Word :=
  (((DigestGate.bit (i-offset) second ||| DigestGate.bit i first) <<< (3:ℕ)) + base) +
     18446744073709550256#64

private theorem slot_point (i : Word) :
    slot i 0x18d0 223142400 183091200 6717440 =
      if (point i.toNat).2.1 < 256 then 5000 else 4992 := by
  have lt (a b : Word) : BitVec.ult a b = true ↔ a.toNat < b.toNat := by
    simp [BitVec.ult]
  unfold slot DigestGate.bit
  simp only [lt, BitVec.toNat_sub]
  have hi := i.isLt
  generalize i.toNat = n at *
  change (((if (2^64 - 223142400 + n) % 2^64 < 6717440 then 1#64 else 0) |||
    (if n < 183091200 then 1#64 else 0)) <<< (3:ℕ)) + 0x18d0 + _ = _
  unfold point
  split_ifs <;> first | rfl | (simp only at *; omega)


private def idx (hi tab raw : Word) :=
  hi + tab + ((raw >>> (18:ℕ)) &&& 127) +
    (((raw >>> (18:ℕ) >>> (7:ℕ)) &&& 15) * 4992)

private def addr (v : Word) := (rv64_remu v 5265 <<< (2:ℕ)) + 0xff6000

private theorem idx_nat (s : MachineState) (ht : Hot.Table s) (q v raw : Word) :
    (idx (rv64_remu (rv64_divu q 75723) 29 * 10782720)
      ((s.getWord32 (addr v)).zeroExtend 64) raw).toNat = flat q.toNat v.toNat raw.toNat := by
  have shift : raw >>> (18:ℕ) >>> (7:ℕ) = raw >>> (25:ℕ) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have hl : ((s.getWord32 (addr v)).zeroExtend 64).toNat = Hot.tableWord (v.toNat%5265) := Hot.lut s ht v
  unfold idx
  rw [shift, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_mul, Hot.low7, Hot.low4, hl]
  exact Hot.index_sum (q.toNat/75723%29) (v.toNat%5265) (raw.toNat/2^18%128) (raw.toNat/2^25%16)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

private def load (s : MachineState) :=
  (s.setReg .x14 ((s.getWord32 (s.getReg .x14)).zeroExtend 64)).setPC (s.pc+4)

private theorem load_step (s : MachineState) (hp : s.pc = 0x1310)
    (ok : accessValid (s.getReg .x14) 4 = true) :
    Steps im s 1 1 (load s) := by
  have h : CodeAt im 0x1310 [0x00076703#32] := CodeAt.sub target_at' 5 1 (by decide)
  have f : fetch im s = some (.base (.LWU .x14 .x14 0)) := (h.fetch s hp).trans rfl
  refine Steps.step f ?_ (Steps.refl _)
  rw [classify_sound (m := .load .wu .x14 .x14 0) (by rfl), Micro.exec,
    show s.getReg .x14 + 0 = s.getReg .x14 from BitVec.add_zero _, LoadKind.width, if_pos ok]
  rfl

private def tagAddr (s : MachineState) :=
  slot (idx (s.getReg .x13) (s.getReg .x14) (s.getReg .x6))
    (s.getReg .x2) (s.getReg .x29) (s.getReg .x30) (s.getReg .x31)

private theorem computed (s : MachineState) {mark : Mark} (h : TargetReady s mark)
    {a : BitVec 256} (out : DigestGate.Parsed a s) :
    tagAddr (load (look.res.toState s)) =
      if (point (flat (combine (v a) (z a)).toNat (v a).toNat (unpackWord a 0).toNat)).2.1 < 256
        then 5000 else 4992 := by
  change slot (idx (rv64_remu (s.getReg .x15) (s.getReg .x27) * s.getReg .x28)
    ((s.getWord32 ((rv64_remu (s.getReg .x7) (s.getReg .x4) <<< (2:ℕ)) + s.getReg .x3)).zeroExtend 64)
    (s.getReg .x6)) (s.getReg .x2) (s.getReg .x29) (s.getReg .x30) (s.getReg .x31) = _
  rw [h.radix, h.stride, h.period, h.lut, h.state, h.offset, h.first, h.second, slot_point]
  rw [out.carry, out.raw, out.first]
  exact congrArg (fun i => if (point i).2.1 < 256 then (5000:Word) else 4992)
    (idx_nat s h.table _ _ _)

theorem target_run {s : MachineState} {a : BitVec 256} {mark : Mark}
    (pc : s.pc = 0x12fc) (out : DigestGate.Parsed a s) (ready : TargetReady s mark) :
    ∃ t, Steps im s 23 35 t ∧ t.pc = 0x1358 ∧ DigestGate.Target mark a t ∧
      RegsPreserved [.x13,.x14,.x15,.x24] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  let u := look.res.toState s
  let b := load u
  have c₁ : CodeAt im 0x12fc lookCode := CodeAt.sub target_at' 0 5 (by decide)
  have c₂ : CodeAt im 0x1314 lastCode := CodeAt.sub target_at' 6 17 (by decide)
  have first : Steps im s 5 14 u := symRun_sound look c₁ s pc (by exact True.intro)
  have ok : accessValid (u.getReg .x14) 4 = true := by
    change accessValid ((rv64_remu (s.getReg .x7) (s.getReg .x4) <<< (2:ℕ)) + s.getReg .x3) 4 = true
    rw [ready.period, ready.lut]
    exact Hot.lutaddr _
  have lastOk : lastPart.res.obligs b := by
    change accessValid (tagAddr b) 8 = true
    rw [show tagAddr b = _ from computed s ready out]
    split <;> decide
  have final : Steps im b 17 20 _ := symRun_sound lastPart c₂ b rfl lastOk
  refine ⟨lastPart.res.toState b, (first.trans (load_step u rfl ok)).trans final, rfl, ?_, ?_, ?_⟩
  · intro good
    change (s.getMem (tagAddr b)).toNat = _
    rw [show tagAddr b = _ from computed s ready out, ← (coordinates_eq good).2]
    exact ready.tokens _
  · have ureg : RegsPreserved [.x13,.x14] s u :=
      SymState.regsPreserved (st := look.res.st) (by decide) s _
    have breg : RegsPreserved [.x14] u b := by
      intro r hr
      cases r <;> first | rfl | exact False.elim (hr (by decide))
    have endreg : RegsPreserved [.x13,.x14,.x15,.x24] b (lastPart.res.toState b) :=
      SymState.regsPreserved (st := lastPart.res.st) (by decide) b _
    intro r hr
    refine (endreg r hr).trans ((breg r ?_).trans (ureg r ?_)) <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢
    · exact hr.2.1
    · exact ⟨hr.1, hr.2.1⟩
  · intro p
    rfl


/-- After both comparisons the unmatched branch is at the counter
increment. The matched one is at the jump to the coordinates call. -/
theorem route (r : Alias29.U2752.SignerLog.Cap.Ready entry h i s) (target : TargetReady s mark) (a : BitVec 256) :
    ∃ t, Steps im (reply s a) (59 + ticks a) (89 + ticks a) t ∧
      t.pc = nextPC 0x1358 mark a ∧ Frame s t ∧
      ∀ p, t.getMem p = (reply s a).getMem p := by
  obtain ⟨front, pc, out, f⟩ := parse r a
  obtain ⟨u, compute, up, aim, regs, mem⟩ := target_run pc out (f.ready target)
  have code : CodeAt im u.pc DigestGate.test := by rw [up]; exact test_at'
  have compare := DigestGate.dispatch code out (regs _ (by decide)) (regs _ (by decide)) aim
  rw [up] at compare
  exact ⟨_, (front.trans compute).trans compare, rfl, (f.target regs mem).setPC _,
    fun p => mem p⟩

#print axioms body_at'
#print axioms call
#print axioms parse
#print axioms target_run
#print axioms route

end Alias29.U2752.Signer.Scan.Log

namespace Alias29.U2752.SignerLog.Cap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest.SaltWire.Machine

/-- `Ready.call` for the capped `Ready`, so that `ready.call` keeps its meaning. -/
theorem Ready.call {s entry : MachineState} {i : Nat} {h : Hash} (ready : Ready entry h i s) :
    Call Alias29.U2752.SignerLog.History.im s (Alias29.U2752.Signer.Scan.atHash s) 12 12
      (Alias29.Contest.SaltWire.index entry h i) :=
  Alias29.U2752.Signer.Scan.Log.call ready

end Alias29.U2752.SignerLog.Cap
