import SignLogCapLeafInv2752
import SignLowerTipIndex
import SignLogHeapSeek2752

/-! See docs/reduction/SignLogCapSearch2752.md, "Cut costs", and
docs/reduction/SignLogCapSearchArrival2752.md. The machine half of the
leaf record cut of the HT2 engine, as plain steps between the two hash
calls: from word 65 of a leaf frame, the triple load, the first hash
call, the pad, the second hash call, the empty links and the record
build and close, returning at word 18 (seek + 72). Every write lies in
`Touched`, and the END word grows by one record. -/
namespace Alias29.U2752.LogCap.View
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached (Layer)
open LowerFrames (addr count w base addr_nat aligned count_le leafIndex leafIndex_lt leaf_index)
open LogHeap (lists capacity)
open TopSeek (word)
open Tree (used ordinary blocks)
open Geom (listNat)
set_option autoImplicit false
set_option maxRecDepth 20000

variable {l : Layer} {s t : MachineState} {q : Nat} {im : Image} {x : Word}

theorem word_at (hq : q < 1984) (s : MachineState) (o : Nat) :
    word s (addr q) o = (s.getWord32 (addr q + BitVec.ofNat 64 o)).zeroExtend 64 :=
  TopSeek.word_eq_getWord32 (aligned hq rfl) s o

theorem start_word (hq : q < 1984) (fx : Fixed l q s) : word s (addr q) 0 = lists l q := by
  have h := Geom.listNat_high l hq
  rw [word_at hq, show (BitVec.ofNat 64 0 : Word) = 0 from rfl, fx.start,
    CapEngine.zext_trunc (by rw [Geom.lists_nat l q (by omega)]; omega)]

theorem end_word (hq : q < 1984) (fl : Filled l q s) :
    word s (addr q) 4 = lists l q + w (32 * used l s q) := by
  have h := Geom.listNat_high l hq
  have n := Geom.slot_nat l hq fl.room
  have r := fl.room
  rw [word_at hq, show (BitVec.ofNat 64 4 : Word) = 4 from rfl, fl.finish,
    CapEngine.zext_trunc (by rw [n]; omega)]

theorem parent_val (hq : q < 1984) :
    ((w q >>> (1 : Nat)) <<< (6 : Nat)) + 0x92000 = addr (q/2) := by
  apply BitVec.eq_of_toNat_eq
  rw [addr_nat (by omega), BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, show (0x92000 : Word).toNat = 0x92000 from rfl, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  unfold base
  omega

theorem parent_word (hq : q < 1984) (fx : Fixed l q s) : word s (addr q) 20 = addr (q/2) := by
  rw [word_at hq, show (BitVec.ofNat 64 20 : Word) = 20 from rfl, fx.parent, parent_val hq,
    CapEngine.zext_trunc (by rw [addr_nat (by omega)]; unfold base; omega)]

theorem triple_word (fr : Frame l q) (lf : count l / 2 ≤ q) (fx : Fixed l q s) :
    word s (addr q) 40 = 72 * w (leafIndex l q) + 0x80000 ∧
      (72 * w (leafIndex l q) + 0x80000 : Word).toNat = 72 * leafIndex l q + 0x80000 := by
  have hq := frame_lt fr
  have li := leafIndex_lt lf fr.2
  have cl := count_le l
  have nv : (72 * w (leafIndex l q) + 0x80000 : Word).toNat = 72 * leafIndex l q + 0x80000 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      show (72 : Word).toNat = 72 from rfl, show (0x80000 : Word).toNat = 0x80000 from rfl]
    omega
  refine ⟨?_, nv⟩
  rw [word_at hq, show (BitVec.ofNat 64 40 : Word) = 40 from rfl, fx.triple lf,
    leaf_index lf fr.2, CapEngine.zext_trunc (by rw [nv]; omega)]

theorem listNat_mod (l : Layer) : ∀ j, listNat l j % 8 = 0
  | 0 => by rw [Geom.listNat]
  | j+1 => by rw [Geom.listNat]; have := listNat_mod l j; omega

theorem wh_reg (u : MachineState) (a : BitVec 256) (r : Reg) : (writeHash u a).getReg r = u.getReg r := by
  rw [writeHash, MachineState.getReg_setPC, MachineState.getReg_writeWords]

theorem word_outside {u : MachineState} (M : ∀ a, CapEngine.Outside a → u.getMem a = s.getMem a)
    (hq : q < 1984) (o : Nat) (ho : (alignToDword (BitVec.ofNat 64 o)).toNat < 64) :
    word u (addr q) o = word s (addr q) o := by
  unfold word
  rw [M]
  right
  rw [BitVec.toNat_add, addr_nat (Nat.le_of_lt hq)]
  unfold base
  omega

theorem in_list (lo : listNat l q ≤ x.toNat) (hi : x.toNat < listNat l q + 72 * capacity l q) :
    Touched l q x := Or.inr (Or.inr ⟨lo, hi⟩)

/-- The leaf record cut of the HT2 engine between its hash calls. -/
theorem leaf_chain (c : CodeAt im 0x4f2c CapEngine.front) (hc : CodeAt im 0x3c54 CapEngine.helperCode)
    (H : MachineState → BitVec 256)
    (pc : s.pc = TopSeek.loc 0x4f2c 65) (x4 : s.getReg .x4 = addr q) (rg : Regs s)
    (fr : Frame .ht2 q) (lf : count .ht2 / 2 ≤ q) (fx : Fixed .ht2 q s) (fl : Filled .ht2 q s)
    (room : used .ht2 s q + 1 ≤ capacity .ht2 q) :
    ∃ s1 s2 t n,
      Steps im s 30 30 s1 ∧ s1.pc = TopSeek.loc 0x4f2c 95 ∧ Regs s1 ∧
      Steps im (writeHash s1 (H s1)) 15 15 s2 ∧ s2.pc = TopSeek.loc 0x4f2c 111 ∧ Regs s2 ∧
      Steps im (writeHash s2 (H s2)) (3 + (27+n)) (3 + (45+n)) t ∧ n ≤ 7 * used .ht2 s q + 10 ∧
      t.pc = LowerFrames.seekPC .ht2 + 72 ∧ t.getReg .x4 = addr q ∧ Regs t ∧
      (∀ a, ¬ Touched .ht2 q a → t.getMem a = s.getMem a) ∧
      t.getMem (addr q) = replaceWord32 (s.getMem (addr q)) 1
        ((lists .ht2 q + w (32*(used .ht2 s q + 1))).truncate 32) := by
  have hq := frame_lt fr
  have lq : 512 ≤ q := lf
  have cq : q < 1024 := fr.2
  have hl := Geom.listNat_high .ht2 hq
  have low := Geom.listNat_low .ht2 q
  have lm := listNat_mod .ht2 q
  have ln := Geom.lists_nat .ht2 q (by omega)
  have aq := addr_nat (Nat.le_of_lt hq)
  have ap := addr_nat (show q/2 ≤ 1984 by omega)
  unfold base at aq ap
  obtain ⟨tr, trn⟩ := triple_word fr lf fx
  have tri : CapEngine.tripleOf s = 72 * w (leafIndex .ht2 q) + 0x80000 := by
    rw [CapEngine.tripleOf_word, x4, tr]
  have li := leafIndex_lt lf fr.2
  obtain ⟨s1, r1, p1, k1, m1⟩ := CapEngine.leaf_load c pc rg.buffer
    (by rw [x4]; refine ⟨by omega, ?_⟩; unfold MEMORY_BYTES; omega)
    (by rw [tri]; refine ⟨by rw [trn]; omega, ?_⟩; unfold MEMORY_BYTES; rw [trn]; omega)
    (by rw [tri, trn]; omega)
  have g1 : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x17 → r ≠ .x18 →
      (writeHash s1 (H s1)).getReg r = s.getReg r := fun r a b c d e => by
    rw [wh_reg, k1 r a b c d e]
  obtain ⟨s2, r2, p2, k2, m2⟩ := CapEngine.leaf_pad (s := writeHash s1 (H s1)) c
    (by show s1.pc + 4 = _; rw [p1]; decide)
    (by rw [g1 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact rg.buffer)
    (by rw [g1 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact rg.input)
  have g2 : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x17 → r ≠ .x18 →
      (writeHash s2 (H s2)).getReg r = s.getReg r := fun r a b c d e => by
    rw [wh_reg, k2 r a b, g1 r a b c d e]
  obtain ⟨s3, r3, p3, _, k3, m3⟩ := CapEngine.leaf_limbs (s := writeHash s2 (H s2)) c
    (by show s2.pc + 4 = _; rw [p2]; decide)
  have g3 : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x17 → r ≠ .x18 → r ≠ .x19 →
      s3.getReg r = s.getReg r := fun r a b c d e f => by
    rw [k3 r e f, g2 r a b c d e]
  have M1 : ∀ a, CapEngine.Outside a → (writeHash s1 (H s1)).getMem a = s.getMem a := by
    intro a ha
    rw [CapEngine.hash_frame (by
      rw [k1 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact rg.input) _ a ha,
      m1 a ha]
  have M2 : ∀ a, CapEngine.Outside a → (writeHash s2 (H s2)).getMem a = s.getMem a := by
    intro a ha
    rw [CapEngine.hash_frame (by
      rw [k2 _ (by decide) (by decide), g1 _ (by decide) (by decide) (by decide) (by decide)
        (by decide)]; exact rg.input) _ a ha, m2 a ha, M1 a ha]
  have M3 : ∀ a, CapEngine.Outside a → s3.getMem a = s.getMem a := fun a ha => by
    rw [m3 a, M2 a ha]
  have x43 : s3.getReg .x4 = addr q := by
    rw [g3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact x4
  have cap := Nat.le_of_lt (Nat.lt_of_succ_le room)
  have nk := Geom.slot_nat .ht2 hq (Nat.le_of_lt (Nat.lt_of_succ_le room))
  have eOf : CapEngine.endOf s3 = lists .ht2 q + w (32 * used .ht2 s q) := by
    rw [CapEngine.endOf_word, x43, word_outside M3 hq 4 (by decide), end_word hq fl]
  have sOf : CapEngine.startOf s3 = lists .ht2 q := by
    rw [CapEngine.startOf_word, x43, word_outside M3 hq 0 (by decide), start_word hq fx]
  have pOf : CapEngine.parentOf s3 = addr (q/2) := by
    rw [CapEngine.parentOf_word, x43, word_outside M3 hq 20 (by decide), parent_word hq fx]
  have x6 : s3.getReg .x6 = addr 1 := by
    rw [g3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact rg.root
  have x7 : s3.getReg .x7 = 0 := by
    rw [g3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact rg.mode
  have x12 : s3.getReg .x12 = 0x2040 := by
    rw [g3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact rg.input
  obtain ⟨t, n, rt, nb, pt, _, kt, endm, _, other⟩ := CapEngine.record_run c hc p3
    (by rw [x43]; refine ⟨by omega, ?_⟩; unfold MEMORY_BYTES; omega)
    (by rw [x12]; exact ⟨by decide, by unfold MEMORY_BYTES; decide⟩)
    (by rw [pOf]; refine ⟨by omega, ?_⟩; unfold MEMORY_BYTES; omega)
    (by rw [pOf, eOf, nk, ap]; omega)
    (by
      rw [pOf, x6]; intro e
      have := congrArg BitVec.toNat e
      rw [ap, addr_nat (by decide)] at this; unfold base at this; omega)
    x7 (used .ht2 s q) (by rw [eOf, sOf]) (by omega)
    (by
      intro i hi
      rw [sOf]
      have ni := Geom.slot_nat .ht2 hq (show i ≤ capacity .ht2 q by omega)
      refine ⟨by rw [ni]; omega, ?_⟩
      unfold MEMORY_BYTES; rw [ni]; omega)
    (by rw [x43, sOf, ln, aq]; omega)
  have GT : ∀ r, r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 →
      r ≠ .x17 → r ≠ .x18 → r ≠ .x19 → r ≠ .x26 → t.getReg r = s.getReg r :=
    fun r a b c d e f g h i j k => by rw [kt r a b c d e f g j k, g3 r b c d h i j]
  have RS1 : Regs s1 := regs_keep rg (fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact k1 _ (by decide) (by decide) (by decide) (by decide) (by decide))
  have RS2 : Regs s2 := regs_keep rg (fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (k2 _ (by decide) (by decide)).trans
        (g1 _ (by decide) (by decide) (by decide) (by decide) (by decide)))
  have RSt : Regs t := regs_keep rg (fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact GT _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide))
  have k1' := Nat.lt_of_succ_le room
  refine ⟨s1, s2, t, n, r1, p1, RS1, r2, p2, RS2, r3.trans rt, nb, by rw [pt]; decide,
    by rw [GT _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]; exact x4, RSt, ?_, ?_⟩
  · intro a ua
    have ho : CapEngine.Outside a := by
      by_contra no
      exact ua (Or.inr (Or.inl no))
    rw [other a ?_ ?_ ?_ ?_ ?_ ?_, M3 a ho]
    · rw [x43]; intro e; exact ua (Or.inl e)
    · intro e; apply ua; apply in_list <;> rw [e, eOf, nk] <;> omega
    · intro e; apply ua
      apply in_list <;> rw [e, BitVec.toNat_add, eOf, nk, show (8 : Word).toNat = 8 from rfl] <;> omega
    · intro e; apply ua
      apply in_list <;> rw [e, BitVec.toNat_add, eOf, nk, show (16 : Word).toNat = 16 from rfl] <;> omega
    · intro e; apply ua
      apply in_list <;> rw [e, BitVec.toNat_add, eOf, nk, show (24 : Word).toNat = 24 from rfl] <;> omega
    · intro i hi e; apply ua
      have ni := Geom.slot_nat .ht2 hq (show i ≤ capacity .ht2 q by omega)
      apply in_list <;> rw [e, BitVec.toNat_add, sOf, show (lists .ht2 q + BitVec.ofNat 64 (32*i)).toNat = _ from ni,
        show (24 : Word).toNat = 24 from rfl] <;> omega
  · have ao : CapEngine.Outside (addr q) := Or.inr (by rw [aq]; omega)
    have sum : lists .ht2 q + w (32 * used .ht2 s q) + 32 = lists .ht2 q + w (32*(used .ht2 s q + 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ln, show (32 : Word).toNat = 32 from rfl]
      omega
    rw [x43, M3 _ ao, eOf, sum] at endm
    exact endm

theorem mem_get {u : MachineState} (hm : u.mem = s.mem) (a : Word) : u.getMem a = s.getMem a := by
  simp only [MachineState.getMem, hm]

theorem w32_get {u : MachineState} (hm : u.mem = s.mem) (a : Word) :
    u.getWord32 a = s.getWord32 a := by
  rw [WordMem.getWord32_eq, WordMem.getWord32_eq, mem_get hm]

theorem fixed_mem {u : MachineState} {j : Nat} (hm : u.mem = s.mem) (fx : Fixed l j s) : Fixed l j u :=
  ⟨by rw [w32_get hm]; exact fx.start, by rw [w32_get hm]; exact fx.limit,
    by rw [w32_get hm]; exact fx.modulus, by rw [w32_get hm]; exact fx.left,
    by rw [w32_get hm]; exact fx.parent, by rw [mem_get hm]; exact fx.header,
    fun h => by rw [w32_get hm]; exact fx.triple h⟩

theorem used_mem {u : MachineState} {j : Nat} (hm : u.mem = s.mem) : used l u j = used l s j := by
  unfold used word; rw [mem_get hm]

theorem filled_mem {u : MachineState} {j : Nat} (hm : u.mem = s.mem) (fl : Filled l j s) :
    Filled l j u :=
  ⟨by rw [w32_get hm, used_mem hm]; exact fl.finish, by rw [used_mem hm]; exact fl.room⟩

theorem cap_window (c : CodeAt im 0x4f2c CapEngine.front) : LogHeap.Seek.Window im 0x4f2c := by
  refine ⟨.ht2, ?_⟩
  have h := ShrincsGolfCandidate.S2795.Machine.Base.CodeAt.sub c 0 65 (by decide +kernel)
  rw [show (CapEngine.front.drop 0).take 65 = LogHeap.Seek.words .ht2 by decide +kernel,
    show (0x4f2c : Word) + BitVec.ofNat 64 (4 * 0) = 0x4f2c from rfl] at h
  exact h

theorem cap_room (c : CodeAt im 0x4f2c CapEngine.front) :
    CodeAt im (TopSeek.loc 0x4f2c 1) (LowerSeek.slice 1 3) := by
  have h := ShrincsGolfCandidate.S2795.Machine.Base.CodeAt.sub c 1 3 (by decide +kernel)
  rw [show (CapEngine.front.drop 1).take 3 = LowerSeek.slice 1 3 by decide +kernel] at h
  exact h

/-- The whole leaf record cut of the HT2 engine, from a seek at a leaf
frame with room: its steps around the two hash calls, the return into
the parent, and the drops of both potentials. -/
theorem leaf_cut (c : CodeAt im 0x4f2c CapEngine.front) (hc : CodeAt im 0x3c54 CapEngine.helperCode)
    (H : MachineState → BitVec 256) (sk : Seek .ht2 q s) (lf : count .ht2 / 2 ≤ q)
    (room : used .ht2 s q + 1 ≤ capacity .ht2 q) :
    ∃ s1 s2 t n,
      Steps im s (6+30) (6+30) s1 ∧ s1.pc = TopSeek.loc 0x4f2c 95 ∧ Regs s1 ∧
      Steps im (writeHash s1 (H s1)) 15 15 s2 ∧ s2.pc = TopSeek.loc 0x4f2c 111 ∧ Regs s2 ∧
      Steps im (writeHash s2 (H s2)) (3 + (27+n)) (3 + (45+n)) t ∧ n ≤ 7 * used .ht2 s q + 10 ∧
      Ret .ht2 (q/2) t ∧
      ordinary .ht2 t + Tree.linear + 7 * used .ht2 s q = ordinary .ht2 s ∧
      blocks .ht2 t + 2 = blocks .ht2 s := by
  have hq := frame_lt sk.inside
  have lq : 512 ≤ q := lf
  have cq : q < 1024 := sk.inside.2
  have aq := addr_nat (Nat.le_of_lt hq)
  unfold base at aq
  have fx := sk.inv.fixed q sk.inside
  have fl := sk.inv.filled q sk.inside
  have hl := Geom.listNat_high .ht2 hq
  have ln := Geom.lists_nat .ht2 q (by omega)
  have nk := Geom.slot_nat .ht2 hq (Nat.le_of_lt (Nat.lt_of_succ_le room))
  have notRoot : TopSeek.root s = false := by
    unfold TopSeek.root
    rw [sk.frame, sk.inv.regs.root]
    apply beq_false_of_ne
    intro e
    have := congrArg BitVec.toNat e
    rw [aq, addr_nat (by decide)] at this; unfold base at this; omega
  have notFull : TopSeek.full s = false := by
    unfold TopSeek.full TopSeek.field
    rw [sk.frame, end_word hq fl, word_at hq, show (BitVec.ofNat 64 8 : Word) = 8 from rfl, fx.limit,
      CapEngine.zext_trunc (by rw [Geom.limit_nat .ht2 hq]; omega)]
    simp only [BitVec.ult, nk, Geom.limit_nat .ht2 hq, Bool.not_eq_false', decide_eq_true_eq]
    omega
  have isTip : TopSeek.tip s = true := by
    unfold TopSeek.tip TopSeek.field
    rw [sk.frame, word_at hq, show (BitVec.ofNat 64 16 : Word) = 16 from rfl, fx.left,
      if_neg (by omega)]
    rfl
  obtain ⟨u, ru, pu, x4u, ku⟩ := LogHeap.Seek.seek (.inr ⟨by decide, cap_window c, cap_room c⟩)
    (by rw [sk.pc]; rfl) (by rw [sk.frame]; exact ⟨aligned hq rfl, by unfold MEMORY_BYTES; omega⟩)
  rw [show TopSeek.seekCost s = 6 by simp [TopSeek.seekCost, notRoot, notFull],
    show LowerSeek.seekPC 0x4f2c s = 65 by
      simp [LowerSeek.seekPC, notRoot, notFull, isTip]] at *
  have hm := ku.mem
  have ru' : ∀ r, r ∉ TopSeek.scratch → u.getReg r = s.getReg r := fun r h => ku.regs r h
  have rgu : Regs u := regs_keep sk.inv.regs (fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ru' _ (by decide))
  have uu : used .ht2 u q = used .ht2 s q := used_mem hm
  obtain ⟨s1, s2, t, n, r1, p1, g1, r2, p2, g2, r3, nb, pt, x4t, rgt, keep, hi⟩ :=
    leaf_chain c hc H pu (by rw [x4u]; exact sk.frame) rgu sk.inside lf (fixed_mem hm fx)
      (filled_mem hm fl) (by rw [uu]; exact room)
  rw [uu] at nb hi
  rw [mem_get hm] at hi
  have keep' : ∀ a, ¬ Touched .ht2 q a → t.getMem a = s.getMem a := fun a h => by
    rw [keep a h, mem_get hm]
  have uq := used_q hq room hi
  exact ⟨s1, s2, t, n, ru.trans r1, p1, g1, r2, p2, g2, r3, nb,
    ret_of_record keep' sk (by omega) lf room hi pt x4t rgt,
    ordinary_record keep' sk.inside lf room uq, blocks_record keep' sk.inside lf room uq⟩

shrincs_block fullJump := symRun {} (CapEngine.part 175 1) 0x1000 1

theorem ordinary_mem (hm : t.mem = s.mem) : ordinary l t = ordinary l s := by
  have e : term l t = term l s := funext fun j => by
    have hd : Tree.demand t j = Tree.demand s j := by unfold Tree.demand word; rw [mem_get hm]
    have hc : Tree.cursor t j = Tree.cursor s j := by unfold Tree.cursor word; rw [mem_get hm]
    unfold term Tree.partners Tree.twinsLeft Tree.appends Tree.done Tree.free
    rw [used_mem hm, hd, hc]
  rw [ordinary_eq, ordinary_eq, e, Tree.slots, Tree.slots, Signer.Scan.Stores.UpperOffer.count,
    Signer.Scan.Stores.UpperOffer.count, w32_get hm]

theorem blocks_mem (hm : t.mem = s.mem) : blocks l t = blocks l s := by
  rw [blocks_eq, blocks_eq]
  congr 1
  funext j
  simp only [Tree.free, used, word, mem_get hm]

/-- A seek at a full frame of the HT2 engine jumps to the stop at
0x5414 (word 314) in five steps, writing nothing. -/
theorem seek_full (c : CodeAt im 0x4f2c CapEngine.front) (sk : Seek .ht2 q s) (q2 : 2 ≤ q)
    (full : used .ht2 s q = capacity .ht2 q) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = TopSeek.loc 0x4f2c 314 ∧ TopSeek.Kept s t ∧
      ordinary .ht2 t = ordinary .ht2 s ∧ blocks .ht2 t = blocks .ht2 s := by
  have hq := frame_lt sk.inside
  have aq := addr_nat (Nat.le_of_lt hq)
  unfold base at aq
  have fx := sk.inv.fixed q sk.inside
  have fl := sk.inv.filled q sk.inside
  have hl := Geom.listNat_high .ht2 hq
  have nk := Geom.slot_nat .ht2 hq (Nat.le_of_eq full)
  have notRoot : TopSeek.root s = false := by
    unfold TopSeek.root
    rw [sk.frame, sk.inv.regs.root]
    apply beq_false_of_ne
    intro e
    have := congrArg BitVec.toNat e
    rw [aq, addr_nat (by decide)] at this; unfold base at this; omega
  have isFull : TopSeek.full s = true := by
    unfold TopSeek.full TopSeek.field
    rw [sk.frame, end_word hq fl, word_at hq, show (BitVec.ofNat 64 8 : Word) = 8 from rfl, fx.limit,
      CapEngine.zext_trunc (by rw [Geom.limit_nat .ht2 hq]; omega)]
    have d : (lists .ht2 q + w (32 * used .ht2 s q)).toNat = listNat .ht2 q + 32 * capacity .ht2 q := by
      rw [nk, full]
    unfold BitVec.ult
    rw [d, Geom.limit_nat .ht2 hq]
    simp
  obtain ⟨u, ru, pu, _, ku⟩ := LogHeap.Seek.seek (.inr ⟨by decide, cap_window c, cap_room c⟩)
    (by rw [sk.pc]; rfl) (by rw [sk.frame]; exact ⟨aligned hq rfl, by unfold MEMORY_BYTES; omega⟩)
  rw [show TopSeek.seekCost s = 4 by simp [TopSeek.seekCost, notRoot, isFull],
    show LowerSeek.seekPC 0x4f2c s = 175 by
      simp [LowerSeek.seekPC, LowerSeek.fullIndex, notRoot, isFull]] at *
  have jmp := CapEngine.segment (s := u) c (by decide +kernel) fullJump (by decide) (by decide +kernel)
    pu trivial
  have kj : TopSeek.Kept u (TopSeek.out 0x4f2c 175 fullJump.res u) := TopSeek.kept rfl rfl
  have k := ku.trans kj
  exact ⟨_, ru.trans jmp, TopSeek.dest (x := 0x122c) rfl (by decide), k,
    ordinary_mem k.mem, blocks_mem k.mem⟩

#print axioms leaf_chain
#print axioms seek_full
#print axioms leaf_cut

#print axioms start_word
#print axioms end_word
#print axioms parent_word
#print axioms triple_word

end Alias29.U2752.LogCap.View
