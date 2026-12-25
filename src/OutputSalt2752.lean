import OutputSaltSteps2752
import OutputIssue2752

/-! §3.2 and §3.7. Restamp a 2,752-byte signing output in place.
The generated straight-line code depends only on the supplied layout.
It preserves the original payload even when both slices use the same
word. At most five LD/SD pairs and 47 ordinary cycles are required. -/

namespace Alias29.U2752.SaltWriter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest.SaltWire (Salt)
open Issued.SplitSalt (Buffer)
open Pack (addr addr_nat read_iff)
set_option autoImplicit false

variable {im : Image} {s t u : MachineState} {r : Salt}

def Frame (s t : MachineState) : Prop :=
  ∀ w : Word, w.toNat < 80 ∨ 2832 ≤ w.toNat → t.getMem w = s.getMem w

/-- Preserve every memory cell except the specified output words. -/
def WritesOnly (ids : List Nat) (s t : MachineState) : Prop :=
  ∀ w, (∀ j ∈ ids, w ≠ addr 80 j) → t.getMem w = s.getMem w

/-- Both input buffers are below address 80. -/
theorem Frame.inputs (keep : Frame s t) : readInputs .sign t = readInputs .sign s := by
  have same (base : Nat) (bound : base + 32 ≤ 80) (align : base % 8 = 0) :
      readBuffer t base 32 = readBuffer s base 32 := by
    have size : base + 2752 ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
    have fit : base + 8*4 ≤ MEMORY_BYTES := by omega
    have source := (read_iff s base 4 (readBuffer s base 32) align fit).mp rfl
    refine (read_iff t base 4 _ align fit).mpr ?_
    intro j hj
    exact (keep _ (.inl (by rw [addr_nat size (by omega)]; omega))).trans (source j hj)
  exact congrArg₂ Prod.mk (same 0 (by decide) (by decide)) (same 48 (by decide) (by decide))

private def atBit (s : MachineState) (i : Nat) :=
  (s.getMem (addr 80 (i/64))).getLsbD (i%64)

private theorem read_bit (s : MachineState) {i : Nat} (hi : i < 22016) :
    (readBuffer s 80 2752).getLsbD i = atBit s i := by
  have word := (read_iff s 80 344 (readBuffer s 80 2752) (by decide) (by decide)).mp
    rfl (i/64) (by omega)
  rw [atBit, word, ShrincsGolfCandidate.S2795.Wire.unpackWord, BitVec.getLsbD_extractLsb']
  simp [Nat.div_add_mod, Nat.mod_lt i (by decide : 0 < 64)]

namespace Slice
variable (f : Slice)

def phase := f.words.flatMap f.chunk

/-- Every source starting with bit 64 or above needs only x9. -/
private theorem later {start n : Nat} (late : f.pos + 64 ≤ 64*start) :
    ((List.range' start n).flatMap f.chunk).length = 8*n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons, List.length_append, ih (by omega), f.chunk_size]
    unfold source
    split <;> omega

/-- At most the first two words can need both source limbs. For a
slice starting at salt bit 0 even its first word uses just one limb. -/
theorem phase_size :
    f.phase.length ≤ 8*f.words.length + (if f.src = 0 then 2 else 4) := by
  unfold phase words
  cases PathMemory.span f.pos f.len with
  | zero => simp
  | succ n =>
    rw [List.range'_succ, List.flatMap_cons, List.length_append, f.chunk_size]
    have head : f.source (f.pos/64) = f.src := by unfold source; omega
    rw [head]
    cases n with
    | zero => simp; split_ifs <;> omega
    | succ n =>
      rw [List.range'_succ, List.flatMap_cons, List.length_append, f.chunk_size,
        f.later (by omega)]
      simp only [List.length_cons, List.length_range']
      split_ifs <;> omega

private theorem chunk_bit {j : Nat} (use : j ∈ f.words)
    (write : ∀ w, t.getMem w =
      if w = addr 80 j then f.update r j (s.getMem w) else s.getMem w)
    {i : Nat} (hi : i < 22016) :
    atBit t i = if i/64 = j ∧ f.pos ≤ i ∧ i < f.pos+f.len
      then bit r (f.src+(i-f.pos)) else atBit s i := by
  unfold atBit
  rw [write]
  by_cases same : i/64 = j
  · subst j
    rw [if_pos rfl, f.update_bit _ _ use (by omega), Nat.div_add_mod]
    simp
  · have ne : addr 80 (i/64) ≠ addr 80 j := by
      intro eq
      have e := congrArg BitVec.toNat eq
      rw [addr_nat (by decide) (by omega), addr_nat (by decide) (f.bounds use).1] at e
      omega
    rw [if_neg ne, if_neg (by simp [same])]

/-- Each SD sees the word from its own LD. This also covers a second
visit to a word changed by the previous slice. -/
private theorem emit {ids : List Nat} (use : ∀ j ∈ ids, j ∈ f.words)
    (hc : CodeAt im s.pc (ids.flatMap f.chunk)) (src : Ready s r) :
    ∃ t, Run im s t (ids.flatMap f.chunk) ∧ Ready t r ∧ WritesOnly ids s t ∧
      ∀ i < 22016, atBit t i = if i/64 ∈ ids ∧ f.pos ≤ i ∧ i < f.pos+f.len
        then bit r (f.src+(i-f.pos)) else atBit s i := by
  induction ids generalizing s with
  | nil =>
    refine ⟨s, ⟨.refl _, (BitVec.add_zero _).symm⟩, src, fun _ _ => rfl, ?_⟩
    simp
  | cons j js ih =>
    have hj := use j (by simp)
    rw [List.flatMap_cons] at hc ⊢
    obtain ⟨v, run, ready, write⟩ := f.chunk_run hj (first hc) src
    obtain ⟨t, tail, done, keep, words⟩ :=
      ih (fun i h => use i (List.mem_cons_of_mem _ h)) (run.next hc) ready
    refine ⟨t, run.trans tail, done, ?_, ?_⟩
    · intro w hw
      rw [keep w (fun i h => hw i (List.mem_cons_of_mem _ h)), write,
        if_neg (hw j (List.mem_cons_self ..))]
    · intro i hi
      simp only [words i hi, f.chunk_bit hj write hi, List.mem_cons]
      split_ifs <;> first | rfl | tauto

theorem phase_run (hc : CodeAt im s.pc f.phase) (src : Ready s r) :
    ∃ t, Run im s t f.phase ∧ Ready t r ∧ WritesOnly f.words s t ∧
      ∀ i < 22016, atBit t i = if f.pos ≤ i ∧ i < f.pos+f.len
        then bit r (f.src+(i-f.pos)) else atBit s i := by
  obtain ⟨t, run, ready, keep, bits⟩ := f.emit (ids := f.words) (fun _ h => h) hc src
  refine ⟨t, run, ready, keep, ?_⟩
  intro i hi
  simp only [bits i hi, f.touched]
  split_ifs <;> first | rfl | omega

end Slice

variable (l : Issued.SplitSalt.Layout)

theorem frame (keep : WritesOnly (destinations l) s t) : Frame s t := by
  intro w hw
  apply keep
  intro j hj eq
  have range : j < 344 := by
    rcases List.mem_append.mp hj with lo | hi
    · exact ((low l).bounds lo).1
    · exact ((high l).bounds hi).1
  rw [eq, addr_nat (by decide) range] at hw
  omega

/-- LUI x12, 1 supplies the address base. The two phases use x5–x7
as scratch and preserve the salt in x8 and x9. -/
def code := [0x00001637#32] ++ ((low l).phase ++ (high l).phase)

theorem cycles : (code l).length ≤ 47 := by
  have a := (low l).phase_size
  have b := (high l).phase_size
  have count := stores l
  rw [destinations, List.length_append] at count
  rw [if_pos (show (low l).src = 0 from rfl)] at a
  simp only [code, List.length_append, List.length_cons, List.length_nil]
  split at b <;> omega

theorem run {z : Buffer} (hc : CodeAt im s.pc (code l)) (input : Input s r)
    (old : readBuffer s 80 2752 = z) :
    ∃ t, Run im s t (code l) ∧ Ready t r ∧ WritesOnly (destinations l) s t ∧
      readBuffer t 80 2752 = l.restamp r z := by
  unfold code at hc
  let v := execInstrBr s (.LUI .x12 1)
  have setup : Run im s v [0x00001637] :=
    ⟨.step ((first hc).fetch s rfl) rfl (.refl _), rfl⟩
  have ready : Ready v r := ⟨⟨input.low, input.high⟩, rfl⟩
  have body := setup.next hc
  obtain ⟨u, a, live, left, loBits⟩ := (low l).phase_run (first body) ready
  obtain ⟨t, b, done, right, hiBits⟩ := (high l).phase_run (a.next body) live
  refine ⟨t, setup.trans (a.trans b), done, ?_, ?_⟩
  · intro w hw
    exact (right w (fun j h => hw j (List.mem_append_right _ h))).trans
      (left w (fun j h => hw j (List.mem_append_left _ h)))
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [read_bit _ hi, hiBits i hi, loBits i hi, restamp_bit _ _ _ hi, ← old, read_bit _ hi]
  simp only [low, high, Nat.zero_add]
  rfl

open Issued.SplitSalt (Codec wire pack_stamp)
variable {B : Type} (c : Codec B) {b : Salt × B}

/-- Return to any suffix with the stamped body at address 80 and both
signing inputs unchanged. No knowledge of the payload codec is needed. -/
theorem stamped {suffix : Code} (hc : CodeAt im s.pc (code l ++ suffix))
    (input : Input s r) (old : readOutput size layout .sign s = (wire l c).pack b) :
    ∃ t, Run im s t (code l) ∧ CodeAt im t.pc suffix ∧ Frame s t ∧
      readInputs .sign t = readInputs .sign s ∧
      readOutput size layout .sign t = (wire l c).pack ((wire l c).stamp r b) := by
  obtain ⟨t, steps, _, keep, out⟩ := run l (first hc) input (z := (wire l c).pack b) old
  exact ⟨t, steps, steps.next hc, frame l keep, (frame l keep).inputs,
    out.trans (pack_stamp l c r b).symm⟩

/-- The issue branch still requires the signer's validity check for
the stamped body and digest. The HALT setup adds two ordinary cycles. -/
theorem issue {kg vf : Image} (h : Hash) {valid : Salt × B → BitVec 256 → Prop}
    {digest : BitVec 256} (ok : valid ((wire l c).stamp r b) digest)
    (hc : CodeAt im s.pc (code l ++ Pack.haltCode))
    (input : Input s r) (old : readOutput size layout .sign s = (wire l c).pack b) :
    Issued.Path h im True (Issued.Issue (submission kg im vf) (wire l c) valid r digest) s := by
  obtain ⟨t, steps, halt, _, _, out⟩ := stamped l c hc input old
  exact Pack.issue h (wire l c) ok halt ⟨t, steps.steps, rfl, out⟩

/-- Synthetic layout reaching both bounds. The two ranges start at
the last bit of a word and use two and three words, respectively. -/
def longest : Issued.SplitSalt.Layout :=
  ⟨63, 191, 16, 76, by decide, by decide, by decide, by decide⟩

theorem example_run {z : Buffer} (here : s.pc = 4096) (input : Input s r)
    (old : readBuffer s 80 2752 = z) :
    ∃ t, Steps ⟨code longest, []⟩ s 47 47 t ∧ t.pc = 4284 ∧ Frame s t ∧
      readBuffer t 80 2752 = longest.restamp r z := by
  have hc : CodeAt ⟨code longest, []⟩ s.pc (code longest) := by
    rw [here]; exact CodeAt.self _ (by decide)
  obtain ⟨t, steps, _, keep, out⟩ := run longest hc input old
  refine ⟨t, steps.steps, ?_, frame longest keep, out⟩
  rw [steps.pc, here]
  rfl

/-- Reverse order with a shared word, empty low slice at the end,
and empty high slice inside the other slice. -/
theorem sizes :
    destinations longest = [0, 1, 2, 3, 4] ∧
    destinations ⟨84, 72, 80, 12, by decide, by decide, by decide, by decide⟩ = [1, 2, 1] ∧
    (code ⟨84, 72, 80, 12, by decide, by decide, by decide, by decide⟩).length = 27 ∧
    (code ⟨22016, 21924, 0, 92, by decide, by decide, by decide, by decide⟩).length = 19 ∧
    (code ⟨0, 61, 92, 0, by decide, by decide, by decide, by decide⟩).length = 17 := by
  decide +kernel

#print axioms Frame.inputs
#print axioms frame
#print axioms cycles
#print axioms run
#print axioms stamped
#print axioms issue
#print axioms example_run
#print axioms sizes
end Alias29.U2752.SaltWriter
