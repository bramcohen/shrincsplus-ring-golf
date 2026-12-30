import SignLogCapBlocks2752
import SignLogCode2752
import SignOwnerOfferCode

/-! See docs/reduction/SignLogCapSeekHitWrite2752.md. The hit path of the capped
owner seek window of `SignerLog.image`: words 90-131 after `l.seek` for the three
owner trees. Word 90 is the root test, words 91-102 write the pair packet at x10
and word 103 hashes it, words 104-114 form the digest words and words 115-131
write the record at `x8 = lwu 4(x4)`. Word 132 is the append call
(`LogHeads.Bucket.Site.insertPC`, `l.seek + 528`).

The 42 words equal words 115-156 of the capped HT2 engine (`CapEngine.part 115 42`),
so the engine's symbolic blocks run them. Placed at `b = l.seek - 100`, engine word
`i` sits at `loc b i`, so owner word `k` is `loc b (k+25)`. -/
namespace Alias29.U2752.LogCap.SeekHit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.CapEngine (part rootPair pairLoad pairLimbs build span8 sep_ne Outside
  endOf parentOf Same)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open TopSeek (loc out dest branch Span)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

/-- Owner words 90-131: engine words 115-156. -/
def hitWords : List (BitVec 32) := part 115 42

theorem hitWords_length : hitWords.length = 42 := by decide

theorem hit_at (l : Tree) : CodeAt SignerLog.image (l.seek + 360) hitWords := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-- The placement of the engine numbering on the owner window. -/
def base (l : Tree) : Word := l.seek - 100

theorem base_loc (l : Tree) (k : Nat) : loc (base l) (k+25) = l.seek + BitVec.ofNat 64 (4*k) := by
  unfold loc base
  rw [show 4*(k+25) = 100 + 4*k by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
    show BitVec.ofNat 64 100 = (100 : Word) from rfl, BitVec.sub_add_cancel]

theorem code_at (l : Tree) : CodeAt SignerLog.image (loc (base l) 115) hitWords := by
  rw [show (115 : Nat) = 90 + 25 from rfl, base_loc]
  exact hit_at l

variable {im : Image} {b : Word} {s : MachineState} {i n : Nat} {r : Result} {cfg : Config}

/-- An engine block among words 115-156, run on the owner copy. -/
theorem seg (c : CodeAt im (loc b 115) hitWords)
    (same : (hitWords.drop (i-115)).take n = part i n)
    (run : symRun cfg (part i n) 0x1000 n = some r) (indep : allPcIndep (part i n) = true)
    (lo : 115 ≤ i) (bound : i - 115 + n ≤ 42) (pc : s.pc = loc b i) (valid : r.obligs s) :
    Steps im s r.steps r.cycles (out b i r s) := by
  have sub := CodeAt.sub c (i-115) n (by rw [hitWords_length]; exact bound)
  rw [same, show loc b 115 + BitVec.ofNat 64 (4*(i-115)) = loc b i by
    unfold loc; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega] at sub
  exact symRun_reloc run indep sub s pc valid

/-- Owner word 90 (engine 115): at the root (x4 = x6) jump to word 259
(`l.base`); else on to the pair packet. -/
theorem root_test (c : CodeAt im (loc b 115) hitWords) (pc : s.pc = loc b 115) :
    ∃ t, Steps im s 1 1 t ∧
      t.pc = loc b (if s.getReg .x4 == s.getReg .x6 then 259 else 116) ∧ Same s t := by
  have run := seg c (by decide) rootPair (by decide) (by decide) (by decide) pc trivial
  exact ⟨_, run, branch (r := rootPair.res) (test := s.getReg .x4 == s.getReg .x6)
    0x1240 0x1004 rfl (by decide) (by decide), fun r => by cases r <;> rfl, fun a => rfl⟩

/-- Owner words 91-102 (engine 116-127): the pair packet at x10 = 0x2000. Its dword
0 is the frame's dword at x4+32, dwords 2-5 the limbs of the records x17 and x18,
dwords 6-7 zero; dword 1 is not written. -/
theorem packet (c : CodeAt im (loc b 115) hitWords) (pc : s.pc = loc b 116)
    (buf : s.getReg .x10 = 0x2000) (frame : Span (s.getReg .x4) 64)
    (lo : Span (s.getReg .x17) 16) (hi : Span (s.getReg .x18) 16)
    (lo2 : 0x2060 ≤ (s.getReg .x17).toNat) (hi2 : 0x2060 ≤ (s.getReg .x18).toNat) :
    ∃ t, Steps im s 12 12 t ∧ t.pc = loc b 128 ∧
      t.getReg .x8 = s.getMem (s.getReg .x18 + 8#64) ∧
      (∀ r, r ≠ .x8 → t.getReg r = s.getReg r) ∧ (∀ a, Outside a → t.getMem a = s.getMem a) ∧
      t.getMem 0x2000 = s.getMem (s.getReg .x4 + 32#64) ∧
      t.getMem 0x2008 = s.getMem 0x2008 ∧
      t.getMem 0x2010 = s.getMem (s.getReg .x17) ∧
      t.getMem 0x2018 = s.getMem (s.getReg .x17 + 8#64) ∧
      t.getMem 0x2020 = s.getMem (s.getReg .x18) ∧
      t.getMem 0x2028 = s.getMem (s.getReg .x18 + 8#64) ∧
      t.getMem 0x2030 = 0 ∧ t.getMem 0x2038 = 0 := by
  have l2 := lo.2
  have h2 := hi.2
  unfold MEMORY_BYTES at l2 h2
  have t0 : (8192 : Word).toNat = 8192 := rfl
  have run := seg c (by decide) pairLoad (by decide) (by decide) (by decide) pc (by
    simp only [Result.obligs, pairLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      buf]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    all_goals first
      | decide
      | exact span8 lo _ (by decide) (by decide)
      | exact span8 hi _ (by decide) (by decide)
      | exact span8 frame _ (by decide) (by decide)
      | (apply sep_ne <;> simp only [BitVec.toNat_ofNat, MEMORY_BYTES] <;> omega))
  have M : ∀ a : Word, (out b 116 pairLoad.res s).getMem a = memEval s pairLoad.res.st.mem a :=
    fun a => rfl
  refine ⟨_, run, dest (x := 0x1030) rfl (by decide), rfl, ?_, ?_, ?_⟩
  · intro r h8
    cases r <;> first | exact absurd rfl h8 | rfl
  · intro a ha
    rw [M]
    apply memEval_frame
    intro p hp
    simp only [pairLoad.res, List.mem_cons, List.mem_nil_iff, or_false] at hp
    unfold Outside at ha
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Addr.eval, E.eval, buf] <;>
      intro e <;> rw [e] at ha <;> revert ha <;> decide
  · simp only [M]
    simp (config := {decide := true}) only [pairLoad.res, memEval_cons, memEval_nil, Addr.eval,
      E.eval, BinOp.eval, buf, if_true, if_false]

/-- Owner word 104 (engine 129): x19 = 56; on to the digest words. -/
theorem limbs (c : CodeAt im (loc b 115) hitWords) (pc : s.pc = loc b 129) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = loc b 130 ∧ t.getReg .x19 = 56 ∧
      (∀ r, r ≠ .x19 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have run := seg c (by decide) pairLimbs (by decide) (by decide) (by decide) pc trivial
  refine ⟨_, run, dest (x := 0x1004) rfl (by decide), rfl, ?_, fun a => rfl⟩
  intro r h19
  cases r <;> first | exact absurd rfl h19 | rfl

/-! ### The digest words and the record -/

/-- The bucket modulus: word 12 of the parent frame (`lwu 12(lwu 20(x4))`). -/
def modOf (s : MachineState) : Word := (UnOp.ld LoadKind.wu 4).eval (s.getMem (parentOf s + 8#64))

/-- The low digest word: the low 56 bits of the second hash dword. -/
def lowOf (s : MachineState) : Word := (s.getMem (s.getReg .x12 + 8#64) <<< 8) >>> 8

/-- The high digest word: the third hash dword mod x27 in the top byte, over `lowOf`. -/
def highOf (s : MachineState) : Word :=
  (rv64_remu (s.getMem (s.getReg .x12 + 16#64)) (s.getReg .x27) <<< 56) ||| lowOf s

/-- The record's bucket tag: `((((-1) mod m + 1) mod m) * low + d0 mod m) mod m`. -/
def tagOf (s : MachineState) : Word :=
  rv64_remu (rv64_remu (rv64_remu (-1) (modOf s) + 1) (modOf s) * lowOf s +
    rv64_remu (s.getMem (s.getReg .x12)) (modOf s)) (modOf s)

/-- Owner words 105-131 (engine 130-156), with x19 = 56 from word 104: the record
at `e = lwu 4(x4)` gets the first hash dword at e, `highOf` at e+8, the links x17 and
x18 as the two words at e+16, the tag and a zero link as the two words at e+24. -/
theorem record (c : CodeAt im (loc b 115) hitWords) (pc : s.pc = loc b 130)
    (x19 : s.getReg .x19 = 56)
    (frame : Span (s.getReg .x4) 64) (buf : Span (s.getReg .x12) 24)
    (rec : Span (endOf s) 32) (par : Span (parentOf s) 16)
    (sepP : (parentOf s).toNat + 16 ≤ (endOf s).toNat)
    (sepF : (s.getReg .x4).toNat + 64 ≤ (endOf s).toNat) :
    ∃ t, Steps im s 27 45 t ∧ t.pc = loc b 157 ∧
      t.getReg .x8 = endOf s ∧ t.getReg .x9 = modOf s ∧
      t.getReg .x13 = s.getMem (s.getReg .x12) ∧ t.getReg .x14 = lowOf s ∧
      t.getReg .x15 = highOf s ∧ t.getReg .x16 = tagOf s ∧
      t.getReg .x19 = rv64_remu (s.getMem (s.getReg .x12)) (modOf s) ∧
      (∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x19 →
        t.getReg r = s.getReg r) ∧
      (∀ a, a ≠ endOf s → a ≠ endOf s + 8 → a ≠ endOf s + 16 → a ≠ endOf s + 24 →
        t.getMem a = s.getMem a) ∧
      t.getMem (endOf s) = s.getMem (s.getReg .x12) ∧
      t.getMem (endOf s + 8) = highOf s ∧
      t.getMem (endOf s + 16) = replaceWord32 (replaceWord32 (s.getMem (endOf s + 16)) 0
        ((s.getReg .x17).truncate 32)) 1 ((s.getReg .x18).truncate 32) ∧
      t.getMem (endOf s + 24) = replaceWord32 (replaceWord32 (s.getMem (endOf s + 24)) 0
        ((tagOf s).truncate 32)) 1 0 := by
  have r2 := rec.2; have p2 := par.2; have f2 := frame.2
  unfold MEMORY_BYTES at r2 p2 f2
  have ne : ∀ {p q i j : Word}, p.toNat + i.toNat < MEMORY_BYTES →
      q.toNat + j.toNat < MEMORY_BYTES → p.toNat + i.toNat ≠ q.toNat + j.toNat →
      p + i ≠ q + j := sep_ne
  have run := seg c (by decide) build (by decide) (by decide) (by decide) pc (by
    simp only [Result.obligs, build.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    refine ⟨rec.load 28 (by decide) (by decide), rec.load 24 (by decide) (by decide),
      ne ?_ ?_ ?_, ne ?_ ?_ ?_, ne ?_ ?_ ?_, par.1, par.load 12 (by decide) (by decide),
      ne ?_ ?_ ?_, ne ?_ ?_ ?_, ne ?_ ?_ ?_, frame.load 20 (by decide) (by decide),
      rec.load 20 (by decide) (by decide), rec.1, rec.load 16 (by decide) (by decide),
      span8 rec 8 (by decide) (by decide), span8 rec 0 (by decide) (by decide), frame.1,
      frame.load 4 (by decide) (by decide), span8 buf 16 (by decide) (by decide),
      span8 buf 8 (by decide) (by decide), span8 buf 0 (by decide) (by decide)⟩
    all_goals
      first
      | (change _ + (_ : Word).toNat < 2^24; simp only [BitVec.toNat_ofNat]; unfold endOf parentOf at *; omega)
      | (simp only [BitVec.toNat_ofNat]; unfold endOf parentOf at *; omega))
  have d0 : ¬ endOf s + 0#64 = endOf s + 8#64 := by
    intro e; rw [BitVec.add_right_inj] at e; exact absurd e (by decide)
  have d1 : ¬ endOf s + 0#64 = endOf s + 16#64 := by
    intro e; rw [BitVec.add_right_inj] at e; exact absurd e (by decide)
  have d2 : ¬ endOf s + 0#64 = endOf s + 24#64 := by
    intro e; rw [BitVec.add_right_inj] at e; exact absurd e (by decide)
  have d3 : ¬ endOf s + 8#64 = endOf s + 16#64 := by
    intro e; rw [BitVec.add_right_inj] at e; exact absurd e (by decide)
  have d4 : ¬ endOf s + 8#64 = endOf s + 24#64 := by
    intro e; rw [BitVec.add_right_inj] at e; exact absurd e (by decide)
  have d5 : ¬ endOf s + 16#64 = endOf s + 24#64 := by
    intro e; rw [BitVec.add_right_inj] at e; exact absurd e (by decide)
  have z : endOf s = endOf s + 0#64 := (BitVec.add_zero _).symm
  refine ⟨_, run, dest (x := 0x106c) rfl (by decide), rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · show (_ <<< _) >>> _ = _
    simp only [E.eval, BinOp.eval, x19]
    rfl
  · show _ ||| _ = _
    simp only [E.eval, BinOp.eval, x19]
    rfl
  · show rv64_remu _ _ = _
    simp only [E.eval, BinOp.eval, x19]
    rfl
  · rfl
  · intro r h8 h9 h13 h14 h15 h16 h19
    cases r <;> first | rfl | exact absurd rfl h8 | exact absurd rfl h9 | exact absurd rfl h13 | exact absurd rfl h14 | exact absurd rfl h15 | exact absurd rfl h16 | exact absurd rfl h19
  · intro a a0 a8 a16 a24
    have a0' : ¬ a = endOf s + 0#64 := by rwa [BitVec.add_zero]
    have a8' : ¬ a = endOf s + 8#64 := a8
    have a16' : ¬ a = endOf s + 16#64 := a16
    have a24' : ¬ a = endOf s + 24#64 := a24
    unfold endOf at a0' a8' a16' a24'
    simp only [out, SymState.toState_getMem, build.res, memEval_cons, memEval_nil, Addr.eval,
      E.eval, a0', a8', a16', a24', if_false]
  · rw [z]
    unfold endOf at d0 d1 d2 ⊢
    simp only [out, SymState.toState_getMem, build.res, memEval_cons, memEval_nil, Addr.eval,
      E.eval, d0, d1, d2, if_false, if_true, BinOp.eval, StoreKind.merge]
  · rw [show endOf s + 8 = endOf s + 8#64 from rfl]
    unfold endOf at d3 d4 ⊢
    simp only [out, SymState.toState_getMem, build.res, memEval_cons, memEval_nil, Addr.eval,
      E.eval, d3, d4, if_false, if_true, BinOp.eval, StoreKind.merge, x19]
    rfl
  · rw [show endOf s + 16 = endOf s + 16#64 from rfl]
    unfold endOf at d5 ⊢
    simp only [out, SymState.toState_getMem, build.res, memEval_cons, memEval_nil, Addr.eval,
      E.eval, d5, if_false, if_true, BinOp.eval, StoreKind.merge]
  · rw [show endOf s + 24 = endOf s + 24#64 from rfl]
    unfold endOf
    simp only [out, SymState.toState_getMem, build.res, memEval_cons, memEval_nil, Addr.eval,
      E.eval, if_false, if_true, BinOp.eval, StoreKind.merge, x19]
    rfl

/-! ### The hit path of an owner tree -/

/-- The digest words and the tag as functions of the hash dwords. -/
def low (d1 : Word) : Word := (d1 <<< 8) >>> 8
def high (k d1 d2 : Word) : Word := (rv64_remu d2 k <<< 56) ||| low d1
def tag (m d0 d1 : Word) : Word :=
  rv64_remu (rv64_remu (rv64_remu (-1) m + 1) m * low d1 + rv64_remu d0 m) m

private theorem wh_reg (u : MachineState) (a : BitVec 256) (r : Reg) :
    (writeHash u a).getReg r = u.getReg r := by
  rw [writeHash, MachineState.getReg_setPC, MachineState.getReg_writeWords]

private theorem outside_of {a : Word} (h : 0x2060 ≤ a.toNat) : Outside a := Or.inr h

/-- From owner word 90 of tree `l` at a non-root frame: twelve steps write the pair
packet and stop at the hash call (word 103); after any answer `v`, 28 steps write
the record and reach the append call at `l.seek + 528`. Only x8, x9, x13-x16 and
x19 change among the registers; memory changes at the packet and the record only. -/
theorem hit (l : Tree) (pc : s.pc = l.seek + 360) (notRoot : s.getReg .x4 ≠ s.getReg .x6)
    (x10 : s.getReg .x10 = 0x2000) (x11 : s.getReg .x11 = 64) (x12 : s.getReg .x12 = 0x2040)
    (frame : Span (s.getReg .x4) 64) (fo : 0x2060 ≤ (s.getReg .x4).toNat)
    (lo : Span (s.getReg .x17) 16) (hi : Span (s.getReg .x18) 16)
    (lo2 : 0x2060 ≤ (s.getReg .x17).toNat) (hi2 : 0x2060 ≤ (s.getReg .x18).toNat)
    (rec : Span (endOf s) 32) (par : Span (parentOf s) 16) (po : 0x2060 ≤ (parentOf s).toNat)
    (sepP : (parentOf s).toNat + 16 ≤ (endOf s).toNat)
    (sepF : (s.getReg .x4).toNat + 64 ≤ (endOf s).toNat) :
    ∃ s1, Steps SignerLog.image s 13 13 s1 ∧ s1.pc = l.seek + 412 ∧
      fetch SignerLog.image s1 = some (.base .ECALL) ∧ hashArgumentsValid s1 = true ∧
      (∀ r, r ≠ .x8 → s1.getReg r = s.getReg r) ∧
      (∀ a, Outside a → s1.getMem a = s.getMem a) ∧
      s1.getMem 0x2000 = s.getMem (s.getReg .x4 + 32#64) ∧
      s1.getMem 0x2008 = s.getMem 0x2008 ∧
      s1.getMem 0x2010 = s.getMem (s.getReg .x17) ∧
      s1.getMem 0x2018 = s.getMem (s.getReg .x17 + 8#64) ∧
      s1.getMem 0x2020 = s.getMem (s.getReg .x18) ∧
      s1.getMem 0x2028 = s.getMem (s.getReg .x18 + 8#64) ∧
      s1.getMem 0x2030 = 0 ∧ s1.getMem 0x2038 = 0 ∧
      ∀ v : BitVec 256, ∃ t, Steps SignerLog.image (writeHash s1 v) 28 46 t ∧
        t.pc = l.seek + 528 ∧
        t.getReg .x8 = endOf s ∧ t.getReg .x9 = modOf s ∧
        t.getReg .x13 = v.extractLsb' 0 64 ∧ t.getReg .x14 = low (v.extractLsb' 64 64) ∧
        t.getReg .x15 = high (s.getReg .x27) (v.extractLsb' 64 64) (v.extractLsb' 128 64) ∧
        t.getReg .x16 = tag (modOf s) (v.extractLsb' 0 64) (v.extractLsb' 64 64) ∧
        t.getReg .x19 = rv64_remu (v.extractLsb' 0 64) (modOf s) ∧
        (∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x19 →
          t.getReg r = s.getReg r) ∧
        (∀ a, a ≠ endOf s → a ≠ endOf s + 8 → a ≠ endOf s + 16 → a ≠ endOf s + 24 →
          t.getMem a = (writeHash s1 v).getMem a) ∧
        t.getMem (endOf s) = v.extractLsb' 0 64 ∧
        t.getMem (endOf s + 8) = high (s.getReg .x27) (v.extractLsb' 64 64) (v.extractLsb' 128 64) ∧
        t.getMem (endOf s + 16) = replaceWord32 (replaceWord32 (s.getMem (endOf s + 16)) 0
          ((s.getReg .x17).truncate 32)) 1 ((s.getReg .x18).truncate 32) ∧
        t.getMem (endOf s + 24) = replaceWord32 (replaceWord32 (s.getMem (endOf s + 24)) 0
          ((tag (modOf s) (v.extractLsb' 0 64) (v.extractLsb' 64 64)).truncate 32)) 1 0 := by
  have c := code_at l
  have e115 : s.pc = loc (base l) 115 := by
    rw [pc, show (115 : Nat) = 90 + 25 from rfl, base_loc]; rfl
  obtain ⟨u1, r0, p0, same⟩ := root_test c e115
  have nb : (s.getReg .x4 == s.getReg .x6) = false := beq_false_of_ne notRoot
  rw [nb] at p0
  simp only [Bool.false_eq_true, if_false] at p0
  have g0 : ∀ r, u1.getReg r = s.getReg r := same.1
  have m0 : ∀ a, u1.getMem a = s.getMem a := same.2
  obtain ⟨s1, r1, p1, x8a, k1, m1, b0, b1, b2, b3, b4, b5, b6, b7⟩ := packet c p0
    (by rw [g0]; exact x10) (by rw [g0]; exact frame) (by rw [g0]; exact lo) (by rw [g0]; exact hi)
    (by rw [g0]; exact lo2) (by rw [g0]; exact hi2)
  have G1 : ∀ r, r ≠ .x8 → s1.getReg r = s.getReg r := fun r h => by rw [k1 r h, g0]
  have M1 : ∀ a, Outside a → s1.getMem a = s.getMem a := fun a h => by rw [m1 a h, m0]
  have s1pc : s1.pc = l.seek + 412 := by
    rw [p1, show (128 : Nat) = 103 + 25 from rfl, base_loc]; rfl
  have x12' : s1.getReg .x12 = 0x2040 := by rw [G1 _ (by decide)]; exact x12
  refine ⟨s1, r0.trans r1, s1pc, ?_, ?_, G1, M1, ?_, ?_, ?_, ?_, ?_, ?_, b6, b7, ?_⟩
  · have w : hitWords[13]? = some 0x00000073 := by decide
    refine (CodeAt.fetch_at c 13 _ w s1 ?_).trans rfl
    rw [p1]; unfold loc; rw [BitVec.add_assoc]; rfl
  · exact CapEngine.hash_valid (by rw [G1 _ (by decide)]; exact x10)
      (by rw [G1 _ (by decide)]; exact x11) x12'
  · rw [b0, m0, g0]
  · rw [b1, m0]
  · rw [b2, m0, g0]
  · rw [b3, m0, g0]
  · rw [b4, m0, g0]
  · rw [b5, m0, g0]
  · intro v
    let u := writeHash s1 v
    have gu : ∀ r, r ≠ .x8 → u.getReg r = s.getReg r := fun r h => by rw [wh_reg, G1 r h]
    have Mu : ∀ a, Outside a → u.getMem a = s.getMem a := fun a h => by
      rw [CapEngine.hash_frame x12' v a h, M1 a h]
    have upc : u.pc = loc (base l) 129 := by
      show s1.pc + 4 = _
      rw [p1]; unfold loc; rw [BitVec.add_assoc]; rfl
    obtain ⟨s3, r3, p3, x19, k3, m3⟩ := limbs c upc
    have g3 : ∀ r, r ≠ .x8 → r ≠ .x19 → s3.getReg r = s.getReg r := fun r h8 h19 => by
      rw [k3 r h19, gu r h8]
    have M3 : ∀ a, Outside a → s3.getMem a = s.getMem a := fun a h => by rw [m3, Mu a h]
    have x4' : s3.getReg .x4 = s.getReg .x4 := g3 _ (by decide) (by decide)
    have x12'' : s3.getReg .x12 = s.getReg .x12 := g3 _ (by decide) (by decide)
    have words := Alias29.Images.Pk.writeHash_getMem_words s1 v
    rw [x12'] at words
    have W : ∀ a, s3.getMem a = u.getMem a := m3
    have eOf : endOf s3 = endOf s := by
      unfold endOf; rw [x4', M3 _ (outside_of fo)]
    have f16 : 0x2060 ≤ (s.getReg .x4 + 16#64).toNat := by
      have := frame.2; unfold MEMORY_BYTES at this
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have pOf : parentOf s3 = parentOf s := by
      unfold parentOf; rw [x4', M3 _ (outside_of f16)]
    have p8 : 0x2060 ≤ (parentOf s + 8#64).toNat := by
      have := par.2; unfold MEMORY_BYTES at this
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have mOf : modOf s3 = modOf s := by
      unfold modOf; rw [pOf, M3 _ (outside_of p8)]
    have d0 : s3.getMem (s3.getReg .x12) = v.extractLsb' 0 64 := by
      rw [x12'', x12, W]; exact words.1
    have d1 : s3.getMem (s3.getReg .x12 + 8#64) = v.extractLsb' 64 64 := by
      rw [x12'', x12, W]; exact words.2.1
    have d2 : s3.getMem (s3.getReg .x12 + 16#64) = v.extractLsb' 128 64 := by
      rw [x12'', x12, W]; exact words.2.2.1
    have e4 : (s.getReg .x4).toNat + 64 ≤ (endOf s).toNat := sepF
    have eo : ∀ k : Nat, k < 32 → Outside (endOf s + BitVec.ofNat 64 k) := fun k hk => by
      have := rec.2; unfold MEMORY_BYTES at this
      refine outside_of ?_
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    obtain ⟨t, rt, pt, t8, t9, t13, t14, t15, t16, t19, kt, mt, w0, w8, w16, w24⟩ :=
      record c p3 x19 (by rw [x4']; exact frame) (by rw [x12'', x12]; exact ⟨by decide, by decide⟩)
        (by rw [eOf]; exact rec) (by rw [pOf]; exact par) (by rw [pOf, eOf]; exact sepP)
        (by rw [x4', eOf]; exact sepF)
    have lowE : lowOf s3 = low (v.extractLsb' 64 64) := by unfold lowOf low; rw [d1]
    have highE : highOf s3 = high (s.getReg .x27) (v.extractLsb' 64 64) (v.extractLsb' 128 64) := by
      unfold highOf high; rw [d2, lowE, g3 _ (by decide) (by decide)]
    have tagE : tagOf s3 = tag (modOf s) (v.extractLsb' 0 64) (v.extractLsb' 64 64) := by
      unfold tagOf tag; rw [mOf, d0, lowE]
    refine ⟨t, r3.trans rt, ?_, by rw [t8, eOf], by rw [t9, mOf], by rw [t13, d0],
      by rw [t14, lowE], by rw [t15, highE], by rw [t16, tagE], by rw [t19, d0, mOf], ?_, ?_,
      by rw [← eOf, w0, d0], by rw [eOf] at w8; rw [w8, highE], ?_, ?_⟩
    · rw [pt, show (157 : Nat) = 132 + 25 from rfl, base_loc]; rfl
    · intro r a b c' d e f g
      rw [kt r a b c' d e f g, g3 r a g]
    · intro a a0 a8 a16 a24
      rw [← eOf] at a0 a8 a16 a24
      rw [mt a a0 a8 a16 a24, W]
    · rw [eOf] at w16
      rw [w16, M3 _ (by simpa using eo 16 (by decide)), g3 _ (by decide) (by decide),
        g3 _ (by decide) (by decide)]
    · rw [eOf] at w24
      rw [w24, M3 _ (by simpa using eo 24 (by decide)), tagE]

#print axioms hit_at
#print axioms seg
#print axioms packet
#print axioms record
#print axioms hit

end Alias29.U2752.LogCap.SeekHit
