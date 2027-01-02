import VerifierPathDivide

/-! Field 179 starts on a word boundary in every path profile. The
machine reads two words here. Its BEQ skips all eight splice instructions. -/
namespace Alias29.U2752.Verifier.PathDivide
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open FirstDivide
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

variable {s t u v : MachineState} {k : Fin 4} {m x : Nat}

abbrev readLast.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 8#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .srl e1 (.c 6#64))
  let e3 : E := (.bin .sll e2 (.c 3#64))
  let e4 : E := (.bin .add e3 (.c 80#64))
  let e5 : E := (.bin .and e1 (.c 63#64))
  ⟨⟨{ RegFile.init with r19 := e4, r20 := e5, r21 := (.ld (.bin .add (.reg .x12) (.c 16#64))), r22 := (.ld (.bin .add (.reg .x12) (.c 24#64))), r23 := (.ld e4), r24 := (.ld (.bin .add e3 (.c 88#64))) }, [], [.valid ⟨(some e3), 88#64⟩ 8, .valid ⟨(some e3), 80#64⟩ 8, .valid ⟨(some (.reg .x12)), 24#64⟩ 8, .valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8]⟩, (.ite .eq e5 (.c 0#64) (.c 0x18dc#64) (.c 0x18bc#64)), .branch, 10, 10⟩
theorem readLast : (symRun {} (extract.take 10) 6292 10) = some readLast.res := by rfl

structure Ready (s t : MachineState) (x : Nat) : Prop where
  pc : t.pc = 6364
  out : t.getReg .x13 = Combine.slot 0x5000 35
  lim : t.getReg .x14 = Combine.slot 0x5000 36
  digit : t.getReg .x17 = BitVec.ofNat 64 (x%33536)
  width : t.getReg .x21 = 104
  modulus : t.getReg .x22 = 256
  lo : t.getReg .x23 = s.getMem 2616
  hi : t.getReg .x24 = s.getMem 2624
  zero : t.getReg .x26 = 0 ↔ x/33536 = 0
  frame : Frame s t

private theorem ptr_ok : ∀ k : Fin 4,
    accessValid (ptr k) 8 = true ∧
    accessValid (ptr k + 8) 8 = true ∧
    accessValid (ptr k + 16) 8 = true ∧
    accessValid (ptr k + 24) 8 = true ∧
    0x60cc ≤ (ptr k + 8).toNat ∧ 0x60cc ≤ (ptr k + 16).toNat ∧ 0x60cc ≤ (ptr k + 24).toNat :=
  by decide +kernel

theorem Entry.aligned (e : Entry s k m x) (a : Divided s u m 33536 x 6292) :
    ∃ t, Steps image u 10 10 t ∧ Ready s t x := by
  obtain ⟨_, r8, r16, r24, l8, l16, l24⟩ := ptr_ok k
  have desc := (a.regs .x12 (by decide)).trans e.desc
  have pos := (a.frame _ (.inr l8)).trans e.pos
  have width := (a.frame _ (.inr l16)).trans e.width
  have modulus := (a.frame _ (.inr l24)).trans e.modulus
  have ok : readLast.res.obligs u := by
    simp only [Result.obligs, readLast.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, desc]
    rw [show u.getMem (ptr k + 8#64) = 20288 from pos]
    exact ⟨by decide, by decide, r24, r16, r8⟩
  have code : CodeAt image 6292 (extract.take 10) :=
    CodeAt.sub extract_at 0 10 (by decide)
  have steps := symRun_sound readLast code u a.pc ok
  refine ⟨_, steps, ?_, (a.regs .x13 (by decide)).trans e.out,
    (a.regs .x14 (by decide)).trans e.lim, a.digit, ?_, ?_, ?_, ?_, a.zero, a.frame⟩
  · change (if (u.getMem (u.getReg .x12 + 8) &&& 63) == 0 then 6364 else 6332) = (6364 : Word)
    rw [desc, pos]
    rfl
  · change u.getMem (u.getReg .x12 + 16) = 104
    rw [desc, width]
  · change u.getMem (u.getReg .x12 + 24) = 256
    rw [desc, modulus]
  · change u.getMem (((u.getMem (u.getReg .x12 + 8) >>> (6 : Nat)) <<< (3 : Nat)) + 80) = _
    rw [desc, pos]
    exact a.frame 2616 (by decide)
  · change u.getMem (((u.getMem (u.getReg .x12 + 8) >>> (6 : Nat)) <<< (3 : Nat)) + 88) = _
    rw [desc, pos]
    exact a.frame 2624 (by decide)

/-- Preserve all words outside the division scratch area and the
final path record. Addresses 2616 and 2624 are input words 317 and 318. -/
structure Stored (s t : MachineState) (x : Nat) : Prop where
  field : Combine.record t (Combine.slot 0x5000 35) =
    Combine.low 104 (s.getMem 2616) (s.getMem 2624) + (x%33536) * 2^104
  modulus : t.getMem (Combine.slot 0x5000 35 + 24) = 256
  zero : t.getReg .x26 = 0 ↔ x < 33536
  frame : ∀ p : Word, (p.toNat < 0x6000 ∨ 0x60cc ≤ p.toNat) →
    (p.toNat < 0x5460 ∨ 0x5480 ≤ p.toNat) → t.getMem p = s.getMem p

theorem Ready.stored (r : Ready s u x) (d : Combine.Done u v) :
    Stored s v x := by
  have width : Combine.width u = 104 := by rw [Combine.width, r.width]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← r.out, d.result, Combine.field, width, r.lo, r.hi, r.digit,
      Combine.value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x % 33536 < 2^64)]
  · rw [← r.out, d.modulus, r.modulus]
  · rw [d.regs .x26 (by decide), r.zero, Nat.div_eq_zero_iff_lt (by decide)]
  · intro p hp out
    exact (d.frame p (by rw [r.out]; exact out)).trans (r.frame p hp)

theorem Stored.move (r : Stored s t x) (p : Word) : Stored s (t.setPC p) x :=
  ⟨r.field, r.modulus, r.zero, r.frame⟩

/-- Start the last division with the incoming active span, store the
record, then reach the residual test after the unsigned loop edge. -/
theorem Entry.last (e : Entry s k m x) :
    ∃ t, Steps image s (instructions m (x/33536) + 28) (cycles m (x/33536) + 28) t ∧
      t.pc = 6480 ∧ Stored s t x := by
  have readable : accessValid (s.getReg .x12) 8 = true := by rw [e.desc]; exact (ptr_ok k).1
  have divisor : s.getMem (s.getReg .x12) = BitVec.ofNat 64 33536 := by
    rw [e.desc]; exact e.radix
  obtain ⟨w, divide, result⟩ := run (d := 33536) e.pc e.active (by decide) (by decide)
    readable divisor
  obtain ⟨u, extract, ready⟩ := e.aligned result
  have size : Combine.width u = Combine.pathWidth k.val 35 :=
    (show Combine.width u = 104 by rw [Combine.width, ready.width]; rfl).trans
      (Combine.path_width k 35).symm
  obtain ⟨v, put, done, branch⟩ := Combine.path_run k 35 ready.pc size ready.out ready.lim
  exact ⟨v.setPC 6480, ((divide.trans extract).trans put).trans branch, rfl,
    (ready.stored done).move 6480⟩

#print axioms Entry.aligned
#print axioms Entry.last
end Alias29.U2752.Verifier.PathDivide
