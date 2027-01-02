import Uniform2754StatusPath
import Uniform2754StatusHeaders
import Uniform2754StatusRoot
import LeafMarkPlain
import LeafChain2752
/-!
# Status §2.3, per-hash route: the plain HT3 chains are clean

The clean twin of `LeafMark.plain_run`: on every oracle, every chain query of a plain chain lies
outside L, A and M. Its word zero is `x15<<40 | x29<<33 | x30` (`LeafMark.packet`), and `x30`
holds the chain header `LeafPoly.header`, whose low twelve bits are zero. `x30` is preserved
by every mark step.

KeyEvidence is still needed for the `floor` field and for `certificate_of_paths`. This route
replaces M1–M3 only for the `pk` field (`htree`).
-/
set_option autoImplicit false

namespace Uniform2754.StatusPath.Mark
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery mkQuery_blocks)
open Alias29.U2752.LeafMark
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.StatusClasses
  (IsLocal SeedOrMsg header_outside addr_mkQuery_one)
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

theorem low12_or (a b c : Word) :
    ((a <<< (40 : Nat)) ||| (b <<< (33 : Nat)) ||| c).toNat % 4096 = c.toNat % 4096 := by
  have e : ((a <<< (40 : Nat)) ||| (b <<< (33 : Nat)) ||| c).setWidth 12 = c.setWidth 12 := by
    ext i hi
    simp [BitVec.getElem_setWidth, show i < 33 by omega, show i < 40 by omega]
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at this
  exact this

/-- The chain header has low twelve bits zero. -/
theorem header_low (s : MachineState) : (Alias29.U2752.LeafPoly.header s).toNat % 4096 = 0 := by
  have e : (Alias29.U2752.LeafPoly.header s).setWidth 12 = 0#12 := by
    ext i hi
    unfold Alias29.U2752.LeafPoly.header
    interval_cases i <;> simp [BitVec.getElem_setWidth]
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_setWidth] at this
  exact this

/-- A chain query is off L, A and M when `x30` has low twelve bits zero. -/
theorem chain_off (r : MachineState) (h30 : (r.getReg .x30).toNat % 4096 = 0) :
    Off (mkQuery 1 le_rfl (packet r)) := by
  apply header_outside
  right; left
  have w := addr_mkQuery_one le_rfl (packet r)
  have l := low12_or (r.getReg .x15) (r.getReg .x29) (r.getReg .x30)
  simp only [packet, if_pos] at w
  omega

variable {m : Mode} {s t u : MachineState} {f d k n : Nat}

theorem clean_one (ready : Ready m s f d k) (h30 : (s.getReg .x30).toNat % 4096 = 0)
    (hf : f < 412) (hd : d < 13) (hk : k < last d) (h : Hash) :
    ∃ t, CleanRuns m.image h Off s t (leftCost m + 22) ∧
      Ready m t f d (k+1) ∧ RegsPreserved dirty s t := by
  have bound : d < 22 := by omega
  obtain ⟨b, wb, pc, ptr, rb, _⟩ := mark ready.pc hf bound hk.le ready.step ready.stop ready.ptr
  rw [if_neg hk.ne] at pc
  obtain ⟨r, br, pr, rr, _⟩ := select_run pc
    ((rb .x9 (by cases m <;> decide)).trans ready.digit) bound
  rw [if_pos hd] at pr
  have before (x : Reg) (hx : x ∉ [.x6,.x20,.x24]) : r.getReg x = s.getReg x := by
    simp at hx
    exact (rr x (by simp [hx.2.1])).trans (rb x (by cases m <;> simp [changes, hx.1, hx.2.2]))
  have ports : Ports r := ⟨(before _ (by decide)).trans ready.ports.mode,
    (before _ (by decide)).trans ready.ports.input, (before _ (by decide)).trans ready.ports.len,
    (before _ (by decide)).trans ready.ports.output, (before _ (by decide)).trans ready.ports.radix⟩
  obtain ⟨q, rq, pq, op, ports', valid, query, qr, _⟩ := header_tree pr ports
  obtain ⟨v, qv, pv, step, _, rv, _⟩ := answer_run pq ports' (h (hashInput q))
  have off : Off (hashInput q) := by
    rw [query]
    exact chain_off r (by rw [before _ (by decide)]; exact h30)
  have all := ((CleanRuns.ordinary (h := h) (P := Off) ((wb.trans br).trans rq)).trans
    (CleanRuns.call (h := h) op ports'.mode valid off)).trans (CleanRuns.ordinary qv)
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
    (frame _ (by decide)).trans ready.stop, ?_⟩, ?_⟩
  · rw [step, qr _ (by decide), before _ (by decide), ready.step, BitVec.ofNat_add]
    rfl
  · intro sign
    rw [carry _ (by decide), carry _ (by decide)]
    exact ptr sign
  · intro x hx
    simp [dirty] at hx
    exact frame x (by simp [hx])

theorem clean_repeat (ready : Ready m s f d k) (h30 : (s.getReg .x30).toNat % 4096 = 0)
    (hf : f < 412) (hd : d < 13) (h : Hash) (n : Nat) (total : k+n = last d) :
    ∃ t, CleanRuns m.image h Off s t ((leftCost m + 22)*n) ∧
      Ready m t f d (last d) ∧ RegsPreserved dirty s t := by
  induction n generalizing s k with
  | zero =>
    rw [Nat.add_zero] at total
    subst k
    exact ⟨s, fun _ hu => hu, ready, .refl _ _⟩
  | succ n ih =>
    obtain ⟨u, su, next, ru⟩ := clean_one ready h30 hf hd (by omega) h
    have u30 : (u.getReg .x30).toNat % 4096 = 0 := by rw [ru _ (by decide)]; exact h30
    obtain ⟨t, ut, exit, rt⟩ := ih next u30 (by omega)
    have run := su.trans ut
    rw [Nat.mul_succ, Nat.add_comm ((leftCost m + 22) * n)]
    exact ⟨t, run, exit, fun r hr => (rt r hr).trans (ru r hr)⟩

/-- What a clean chain run keeps for the next chain: `Finished` without the memory frame. -/
structure Done (m : Mode) (s t : MachineState) (f d : Nat) : Prop where
  pc : t.pc = if d+1 < 22 then m.chain else m.tailPC
  digit : t.getReg .x9 = BitVec.ofNat 64 (d+1)
  ptr : Pointers m t (index f (d+1) 0)
  regs : RegsPreserved dirty s t
  lo : t.getMem (endpointAddr d) = t.getReg .x13
  mid : t.getMem (endpointAddr d + 8) = t.getReg .x14
  hi : t.getMem (endpointAddr d + 16) = t.getReg .x15

/-- The clean twin of `plain_run`. -/
theorem clean_plain (ready : Ready m s f d 0) (h30 : (s.getReg .x30).toNat % 4096 = 0)
    (hf : f < 412) (hd : d < 13) (h : Hash) :
    ∃ t, CleanRuns m.image h Off s t ((leftCost m + 22)*last d + (leftCost m + 10)) ∧
      Done m s t f d := by
  obtain ⟨u, su, exit, ru⟩ := clean_repeat ready h30 hf hd h (last d) (Nat.zero_add _)
  obtain ⟨t, ut, done⟩ := terminal exit hf (by omega)
  exact ⟨t, su.trans (CleanRuns.ordinary ut), done.pc, done.digit, done.ptr,
    fun r hr => (done.regs r hr).trans (ru r hr), done.lo, done.mid, done.hi⟩

#print axioms low12_or
#print axioms header_low
#print axioms chain_off
#print axioms clean_one
#print axioms clean_plain

end Uniform2754.StatusPath.Mark
