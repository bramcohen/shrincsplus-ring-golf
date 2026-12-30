import SignLogCapScanRun2752

/-! See docs/reduction/SignLogCapSearch2752.md, "Match". The machine half
of a match in a root child (frame 2 or 3) of the HT2 engine: the pair
hash, the record build and the call of the indexed Append helper at
0x3c54, for any bucket chain the helper finds. Then either the record is
closed and returns into the root, or the search stops at Miss. -/
namespace Alias29.U2752.LogCap.View
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached (Layer)
open LowerFrames (addr count w base addr_nat aligned count_le)
open LogHeap (lists capacity modulus limit)
open TopSeek (word)
open Tree (used demand cursor slot range ordinary blocks done)
open Geom (listNat)
set_option autoImplicit false
set_option maxRecDepth 20000

variable {s : MachineState} {q : Nat}

/-- From the matched pair at word 115 of a root child q with room to the
Append call at word 157, and through the helper for any chain at the
record's bucket. Only the cursor dword of q may differ between u and s. -/
theorem root_child_chain (H : MachineState → BitVec 256) {u : MachineState}
    (pc : u.pc = TopSeek.loc 0x4f2c 115) (x4 : u.getReg .x4 = addr q) (rg : Regs u)
    (q2 : 2 ≤ q) (q3 : q < 4) (fx : Fixed .ht2 q s) (fx1 : Fixed .ht2 1 s) (fl : Filled .ht2 q s)
    (room : used .ht2 s q + 1 ≤ capacity .ht2 q)
    (keepU : ∀ a, a ≠ addr q + 24 → u.getMem a = s.getMem a)
    {a b : Nat} (ha : a < capacity .ht2 (2*q)) (hb : b < capacity .ht2 (2*q+1))
    (x17 : u.getReg .x17 = slot .ht2 (2*q) a) (x18 : u.getReg .x18 = slot .ht2 (2*q+1) b) :
    ∃ s1 s4,
      Steps SignerLog.image u (1+12) (1+12) s1 ∧ s1.pc = TopSeek.loc 0x4f2c 128 ∧ Regs s1 ∧
      Steps SignerLog.image (writeHash s1 (H s1)) (1+27) (1+45) s4 ∧
      s4.pc = LogHeads.appendPC .ht2 ∧ s4.getReg .x4 = addr q ∧ Regs s4 ∧
      s4.getReg .x8 = slot .ht2 q (used .ht2 s q) ∧
      (∀ x, ¬ Touched .ht2 q x → x ≠ addr q + 24 → s4.getMem x = s.getMem x) ∧
      s4.getMem (addr q + 24) = u.getMem (addr q + 24) ∧
      word s4 (slot .ht2 q (used .ht2 s q)) 16 = slot .ht2 (2*q) a ∧
      word s4 (slot .ht2 q (used .ht2 s q)) 20 = slot .ht2 (2*q+1) b ∧
      (∀ i, i < used .ht2 s q → word s4 (slot .ht2 q i) 16 = word s (slot .ht2 q i) 16 ∧
        word s4 (slot .ht2 q i) 20 = word s (slot .ht2 q i) 20) ∧
      (s4.getReg .x16).toNat < modulus .ht2 1 ∧
      word s4 (slot .ht2 q (used .ht2 s q)) 24 = s4.getReg .x16 ∧
      word s4 (slot .ht2 q (used .ht2 s q)) 28 = 0 ∧
      (∀ x : Word, listNat .ht2 q ≤ x.toNat → x.toNat < listNat .ht2 q + 72 * capacity .ht2 q →
        (x.toNat < listNat .ht2 q + 32 * used .ht2 s q ∨ listNat .ht2 q + 32 * used .ht2 s q + 32 ≤ x.toNat) →
        s4.getMem x = s.getMem x) ∧
      s4.getMem (addr q) = s.getMem (addr q) ∧
      LogHeads.Append.bucket s4 = limit .ht2 q (lists .ht2 q) + BitVec.ofNat 64 (4 * (s4.getReg .x16).toNat) ∧
      ∀ (xs : List Word) (d : Word), LogHeads.Append.Chain s4 (LogHeads.Append.bucket s4) xs d →
        ∃ t k, Steps SignerLog.image s4 k k t ∧ k ≤ 2568 ∧
          (LogHeads.Append.Accept s4 xs 256 →
            ∃ t', Steps SignerLog.image t 3 3 t' ∧ t'.pc = LowerFrames.seekPC .ht2 + 72 ∧
              t'.getReg .x4 = addr q ∧ Regs t' ∧
              ∀ x, t'.getMem x = if x = addr q then
                replaceWord32 ((s4.setWord32 d ((slot .ht2 q (used .ht2 s q)).truncate 32)).getMem (addr q)) 1
                  ((slot .ht2 q (used .ht2 s q) + 32).truncate 32)
                else (s4.setWord32 d ((slot .ht2 q (used .ht2 s q)).truncate 32)).getMem x) ∧
          (¬ LogHeads.Append.Accept s4 xs 256 → t.pc = 0x5414 ∧ t.mem = s4.mem ∧ Regs t) := by
  have c := front_at
  have hq : q < 1984 := by omega
  have hl := Geom.listNat_high .ht2 hq
  have low := Geom.listNat_low .ht2 q
  have ln := Geom.lists_nat .ht2 q (by omega)
  have aq := addr_nat (Nat.le_of_lt hq)
  have ap := addr_nat (show q/2 ≤ 1984 by omega)
  unfold base at aq ap
  have s0 := span_slot (show 2*q < 1984 by omega) ha (n := 16) (by decide)
  have s1' := span_slot (show 2*q+1 < 1984 by omega) hb (n := 16) (by decide)
  have n0 := Geom.slot_nat .ht2 (show 2*q < 1984 by omega) (Nat.le_of_lt ha)
  have n1 := Geom.slot_nat .ht2 (show 2*q+1 < 1984 by omega) (Nat.le_of_lt hb)
  have l0 := Geom.listNat_low .ht2 (2*q)
  have l1 := Geom.listNat_low .ht2 (2*q+1)
  have h0 := Geom.listNat_high .ht2 (show 2*q < 1984 by omega)
  have h1 := Geom.listNat_high .ht2 (show 2*q+1 < 1984 by omega)
  obtain ⟨u1, r0, p0, same⟩ := CapEngine.root_pair c pc
  have notRoot : (u.getReg .x4 == u.getReg .x6) = false := by
    rw [x4, rg.root]
    apply beq_false_of_ne
    intro e
    have := congrArg BitVec.toNat e
    rw [aq, addr_nat (by decide)] at this; unfold base at this; omega
  rw [notRoot] at p0
  simp only [Bool.false_eq_true, if_false] at p0
  have g0 : ∀ r, u1.getReg r = u.getReg r := same.1
  obtain ⟨s1, r1, p1, k1, m1⟩ := CapEngine.pair_load c p0 (by rw [g0]; exact rg.buffer)
    (by rw [g0, x4]; exact span_addr hq)
    (by rw [g0, x17]; exact s0) (by rw [g0, x18]; exact s1')
    (by rw [g0, x17]; unfold slot; rw [n0]; omega) (by rw [g0, x18]; unfold slot; rw [n1]; omega)
  have g1 : ∀ r, r ≠ .x8 → (writeHash s1 (H s1)).getReg r = u.getReg r := fun r h => by
    rw [wh_reg, k1 r h, g0]
  obtain ⟨s3, r3, p3, k3, m3⟩ := CapEngine.pair_limbs (s := writeHash s1 (H s1)) c
    (by show s1.pc + 4 = _; rw [p1]; decide)
  have g3 : ∀ r, r ≠ .x8 → r ≠ .x19 → s3.getReg r = u.getReg r := fun r h8 h19 => by
    rw [k3 r h19, g1 r h8]
  have M1 : ∀ x, CapEngine.Outside x → (writeHash s1 (H s1)).getMem x = u.getMem x := by
    intro x hx
    rw [CapEngine.hash_frame (by rw [k1 _ (by decide), g0]; exact rg.input) _ x hx, m1 x hx, same.2]
  have M3 : ∀ x, CapEngine.Outside x → s3.getMem x = u.getMem x := fun x hx => by
    rw [m3 x, M1 x hx]
  have x43 : s3.getReg .x4 = addr q := by rw [g3 _ (by decide) (by decide)]; exact x4
  have nk := Geom.slot_nat .ht2 hq (Nat.le_of_lt (Nat.lt_of_succ_le room))
  have W : ∀ o, (alignToDword (BitVec.ofNat 64 o)).toNat < 64 →
      (alignToDword (BitVec.ofNat 64 o)).toNat ≠ 24 → word s3 (addr q) o = word s (addr q) o :=
    fun o h1 h2 => (word_outside M3 hq o h1).trans (word_keep24 hq keepU o h1 h2)
  have eOf : CapEngine.endOf s3 = lists .ht2 q + w (32 * used .ht2 s q) := by
    rw [CapEngine.endOf_word, x43, W 4 (by decide) (by decide), end_word hq fl]
  have pOf : CapEngine.parentOf s3 = addr (q/2) := by
    rw [CapEngine.parentOf_word, x43, W 20 (by decide) (by decide), parent_word hq fx]
  have x12 : s3.getReg .x12 = 0x2040 := by rw [g3 _ (by decide) (by decide)]; exact rg.input
  have k1' := Nat.lt_of_succ_le room
  obtain ⟨s4, r4, p4, x8s4, k4, other, linkm, x9s4, x16lt, tag24⟩ := CapEngine.build_run c p3
    (by rw [x43]; exact span_addr hq)
    (by rw [x12]; exact ⟨by decide, by unfold MEMORY_BYTES; decide⟩)
    (by rw [eOf]; exact span_slot hq k1' (by decide))
    (by rw [pOf]; refine ⟨by omega, ?_⟩; unfold MEMORY_BYTES; omega)
    (by rw [pOf, eOf, nk, ap]; omega)
    (by rw [x43, eOf, nk, aq]; omega)
  have G4 : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x19 →
      s4.getReg r = u.getReg r :=
    fun r a b c d e f g => by rw [k4 r a b c d e f g, g3 r a g]
  have RS1 : Regs s1 := regs_keep rg (fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact (k1 _ (by decide)).trans (g0 _))
  have RS4 : Regs s4 := regs_keep rg (fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact G4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have x44 : s4.getReg .x4 = addr q := by
    rw [G4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact x4
  have x17' : s3.getReg .x17 = slot .ht2 (2*q) a := by rw [g3 _ (by decide) (by decide)]; exact x17
  have x18' : s3.getReg .x18 = slot .ht2 (2*q+1) b := by rw [g3 _ (by decide) (by decide)]; exact x18
  have a24 : addr q ≠ addr q + 24 := fun e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, aq, show (24 : Word).toNat = 24 from rfl] at this; omega
  have eS : CapEngine.endOf s3 = slot .ht2 q (used .ht2 s q) := eOf
  -- memory below the lists, outside the hash buffer and off the cursor dword
  have frameM : ∀ x : Word, x.toNat < 0xc0000 → CapEngine.Outside x → x ≠ addr q + 24 →
      s4.getMem x = s.getMem x := by
    intro x hx ho h24
    rw [other x ?_ ?_ ?_ ?_, M3 x ho, keepU x h24]
    · intro e; rw [e, eOf, nk] at hx; omega
    · intro e; rw [e, BitVec.toNat_add, eOf, nk, show (8 : Word).toNat = 8 from rfl] at hx; omega
    · intro e; rw [e, BitVec.toNat_add, eOf, nk, show (16 : Word).toNat = 16 from rfl] at hx; omega
    · intro e; rw [e, BitVec.toNat_add, eOf, nk, show (24 : Word).toNat = 24 from rfl] at hx; omega
  have e16 : slot .ht2 q (used .ht2 s q) + alignToDword (BitVec.ofNat 64 16) = CapEngine.endOf s3 + 16 := by
    rw [eOf]; rfl
  have e20 : slot .ht2 q (used .ht2 s q) + alignToDword (BitVec.ofNat 64 20) = CapEngine.endOf s3 + 16 := by
    rw [eOf]; rfl
  have x8v : s4.getReg .x8 = slot .ht2 q (used .ht2 s q) := x8s4.trans eS
  have q21 : q / 2 = 1 := by omega
  have a1 := addr_nat (show 1 ≤ 1984 by decide)
  unfold base at a1
  have m8 : s3.getMem (addr 1 + 8#64) = s.getMem (addr 1 + 8#64) := by
    rw [M3 _ (Or.inr (by rw [BitVec.toNat_add, a1]; decide)), keepU]
    intro e; have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, BitVec.toNat_add, a1, aq, show (24 : Word).toNat = 24 from rfl] at this
    simp at this; omega
  have x9v : (s4.getReg .x9).toNat = modulus .ht2 1 := by
    rw [x9s4, pOf, q21, m8]
    have e1 : (UnOp.ld LoadKind.wu 4).eval (s.getMem (addr 1 + 8#64)) = word s (addr 1) 12 := by
      unfold word; rw [show alignToDword (BitVec.ofNat 64 12) = 8#64 from rfl]; rfl
    rw [e1, TopSeek.word_eq_getWord32 (by rw [a1]) s 12, show BitVec.ofNat 64 12 = (12 : Word) from rfl,
      fx1.modulus, CapEngine.zext_trunc (by decide)]
    decide
  have x16m : (s4.getReg .x16).toNat < modulus .ht2 1 := by
    rw [← x9v]; exact x16lt (fun e => by rw [e] at x9v; exact absurd x9v (by decide))
  have x16w : (s4.getReg .x16).toNat < 2^32 := by
    have : modulus .ht2 1 ≤ 2^32 := by decide
    omega
  have e24 : slot .ht2 q (used .ht2 s q) + alignToDword (BitVec.ofNat 64 24) = CapEngine.endOf s3 + 24 := by
    rw [eOf]; rfl
  have e28 : slot .ht2 q (used .ht2 s q) + alignToDword (BitVec.ofNat 64 28) = CapEngine.endOf s3 + 24 := by
    rw [eOf]; rfl
  refine ⟨s1, s4, r0.trans r1, p1, RS1, r3.trans r4, by rw [p4]; rfl, x44, RS4, x8v, ?_, ?_, ?_, ?_, ?_, x16m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x ua h24
    have ho : CapEngine.Outside x := by
      by_contra no
      exact ua (Or.inr (Or.inl no))
    rw [other x ?_ ?_ ?_ ?_, M3 x ho, keepU x h24]
    · intro e; apply ua; apply in_list <;> rw [e, eOf, nk] <;> omega
    · intro e; apply ua
      apply in_list <;> rw [e, BitVec.toNat_add, eOf, nk, show (8 : Word).toNat = 8 from rfl] <;> omega
    · intro e; apply ua
      apply in_list <;> rw [e, BitVec.toNat_add, eOf, nk, show (16 : Word).toNat = 16 from rfl] <;> omega
    · intro e; apply ua
      apply in_list <;> rw [e, BitVec.toNat_add, eOf, nk, show (24 : Word).toNat = 24 from rfl] <;> omega
  · rw [other _ ?_ ?_ ?_ ?_, M3 _ (Or.inr (by rw [BitVec.toNat_add, aq, show (24 : Word).toNat = 24 from rfl]; omega))]
    all_goals
      intro e; have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_add, aq, eOf, nk, BitVec.toNat_ofNat,
        show (24 : Word).toNat = 24 from rfl, show (8 : Word).toNat = 8 from rfl,
        show (16 : Word).toNat = 16 from rfl] at this
      omega
  · unfold word
    rw [e16, linkm, show byteOffset (BitVec.ofNat 64 16) / 4 = 0 from rfl,
      (WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1, x17']
    exact CapEngine.zext_trunc (by unfold slot; rw [n0]; omega)
  · unfold word
    rw [e20, linkm, show byteOffset (BitVec.ofNat 64 20) / 4 = 1 from rfl,
      (WordMem.extractWord32_replaceWord32_same _ _).2, x18']
    exact CapEngine.zext_trunc (by unfold slot; rw [n1]; omega)
  · intro i hi
    have ni := Geom.slot_nat .ht2 hq (show i ≤ capacity .ht2 q by omega)
    have nn : (slot .ht2 q i + 16).toNat = listNat .ht2 q + 32*i + 16 := by
      unfold slot; rw [BitVec.toNat_add, ni, show (16 : Word).toNat = 16 from rfl]; omega
    have tm : s4.getMem (slot .ht2 q i + 16) = s.getMem (slot .ht2 q i + 16) := by
      rw [other _ ?_ ?_ ?_ ?_, M3 _ (Or.inr (by rw [nn]; omega)), keepU]
      · intro e; have := congrArg BitVec.toNat e
        rw [nn, BitVec.toNat_add, aq, show (24 : Word).toNat = 24 from rfl] at this; omega
      · intro e; have := congrArg BitVec.toNat e; rw [nn, eOf, nk] at this; omega
      · intro e; have := congrArg BitVec.toNat e
        rw [nn, BitVec.toNat_add, eOf, nk, show (8 : Word).toNat = 8 from rfl] at this; omega
      · intro e; have := congrArg BitVec.toNat e
        rw [nn, BitVec.toNat_add, eOf, nk, show (16 : Word).toNat = 16 from rfl] at this; omega
      · intro e; have := congrArg BitVec.toNat e
        rw [nn, BitVec.toNat_add, eOf, nk, show (24 : Word).toNat = 24 from rfl] at this; omega
    unfold word
    rw [show alignToDword (BitVec.ofNat 64 16) = 16 from rfl,
      show alignToDword (BitVec.ofNat 64 20) = 16 from rfl, tm]
    exact ⟨rfl, rfl⟩
  · unfold word
    rw [e24, tag24, show byteOffset (BitVec.ofNat 64 24) / 4 = 0 from rfl,
      (WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1]
    exact CapEngine.zext_trunc x16w
  · unfold word
    rw [e28, tag24, show byteOffset (BitVec.ofNat 64 28) / 4 = 1 from rfl,
      (WordMem.extractWord32_replaceWord32_same _ _).2]
    rfl
  · intro x lo hi ex
    have xa : x ≠ addr q + 24 := fun e => by
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_add, aq, show (24 : Word).toNat = 24 from rfl,
        Nat.mod_eq_of_lt (by omega)] at this
      omega
    have en : (CapEngine.endOf s3).toNat = listNat .ht2 q + 32 * used .ht2 s q := by rw [eOf, nk]
    have ek : ∀ k : Word, k.toNat < 32 → x ≠ CapEngine.endOf s3 + k := fun k hk e => by
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_add, en, Nat.mod_eq_of_lt (by omega)] at this
      omega
    rw [other x (by simpa using ek 0 (by decide)) (ek 8 (by decide)) (ek 16 (by decide)) (ek 24 (by decide)),
      M3 x (Or.inr (by omega)), keepU x xa]
  · rw [other _ ?_ ?_ ?_ ?_, M3 _ (Or.inr (by rw [aq]; omega)), keepU _ a24]
    all_goals
      intro e; have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_add, aq, eOf, nk, BitVec.toNat_ofNat,
        show (24 : Word).toNat = 24 from rfl, show (8 : Word).toNat = 8 from rfl,
        show (16 : Word).toNat = 16 from rfl] at this
      omega
  · have lim8 : s4.getWord32 (addr q + 8) = s.getWord32 (addr q + 8) := by
      rw [WordMem.getWord32_eq, WordMem.getWord32_eq, (aligned_add (addr q) 8 (aligned hq rfl)).1,
        show alignToDword (8 : Word) = 8 from rfl]
      rw [frameM _ (by rw [BitVec.toNat_add, aq, show (8 : Word).toNat = 8 from rfl]; omega)
        (Or.inr (by rw [BitVec.toNat_add, aq, show (8 : Word).toNat = 8 from rfl]; omega))
        (by intro e; have := congrArg BitVec.toNat e
            rw [BitVec.toNat_add, BitVec.toNat_add, aq, show (8 : Word).toNat = 8 from rfl,
              show (24 : Word).toNat = 24 from rfl] at this; omega)]
    have ln := Geom.limit_nat .ht2 hq
    unfold LogHeads.Append.bucket LogHeads.Append.pointer
    rw [x44, lim8, fx.limit, CapEngine.zext_trunc (by rw [ln]; omega)]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have : modulus .ht2 1 ≤ 124 := by decide
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · intro xs d ch
    have p4' : s4.pc = LogHeads.appendPC .ht2 := by rw [p4]; rfl
    have par20 : s4.getWord32 (addr q + 20) = s.getWord32 (addr q + 20) := by
      rw [WordMem.getWord32_eq, WordMem.getWord32_eq, (aligned_add (addr q) 20 (aligned hq rfl)).1,
        show alignToDword (20 : Word) = 16 from rfl]
      rw [frameM _ (by rw [BitVec.toNat_add, aq, show (16 : Word).toNat = 16 from rfl]; omega)
        (Or.inr (by rw [BitVec.toNat_add, aq, show (16 : Word).toNat = 16 from rfl]; omega))
        (by intro e; have := congrArg BitVec.toNat e
            rw [BitVec.toNat_add, BitVec.toNat_add, aq, show (16 : Word).toNat = 16 from rfl,
              show (24 : Word).toNat = 24 from rfl] at this; omega)]
    have near : LogHeads.Append.parent s4 = s4.getReg .x6 := by
      unfold LogHeads.Append.parent LogHeads.Append.pointer
      rw [x44, par20, fx.parent, parent_val hq, RS4.root,
        CapEngine.zext_trunc (by rw [addr_nat (by omega)]; unfold base; omega)]
      congr 1 <;> omega
    obtain ⟨t, k, rt, hk, out⟩ := LogHeads.append_child (l := .ht2) p4'
      (by rw [x44]; exact (span_addr hq).load 20 (by decide) (by decide))
      (by rw [x44]; exact (span_addr hq).load 8 (by decide) (by decide)) near ch
    have dest := LogHeads.append_dest out
    have tr : ∀ r, r ≠ .x1 → r ≠ .x9 → r ≠ .x16 → r ≠ .x17 → r ≠ .x18 → r ≠ .x19 →
        t.getReg r = s4.getReg r := fun r h1 h9 h16 h17 h18 h19 => by
      rw [out.regs r (by unfold LogHeads.Append.clobber; simp [h16, h17, h18, h19])]
      cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h9
    refine ⟨t, k, rt, hk, ?_, ?_⟩
    · intro ok
      have tp := dest.1 ok
      have mm := (out.saved ok).2
      obtain ⟨t', rt', pt', x16', kt', mt'⟩ := CapEngine.finish_run c (s := t)
        (by rw [tp]; rfl) (by rw [tr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x44]; exact span_addr hq)
        (by rw [tr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact RS4.mode)
      have t4 : t.getReg .x4 = addr q := by
        rw [tr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x44]
      have t8 : t.getReg .x8 = slot .ht2 q (used .ht2 s q) := by
        rw [tr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x8v]
      have tm : ∀ y, t.getMem y = (s4.setWord32 d ((slot .ht2 q (used .ht2 s q)).truncate 32)).getMem y := by
        intro y
        unfold MachineState.getMem
        rw [mm, show (LogHeads.Append.loaded (LogHeads.appending .ht2 s4)).getReg .x8 = s4.getReg .x8 from rfl, x8v]
        rfl
      refine ⟨t', rt', by rw [pt']; decide, ?_, ?_, ?_⟩
      · rw [kt' _ (by decide), t4]
      · exact regs_keep RS4 (fun x hx => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            exact (kt' _ (by decide)).trans
              (tr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
      · intro x
        rw [mt', t4, t8, tm, tm]
    · intro bad
      refine ⟨by rw [dest.2 bad]; rfl, (out.miss bad).2, ?_⟩
      exact regs_keep RS4 (fun x hx => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact tr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

/-! ### The root order -/

/-- Words 44-50: at the root the Scan helper saved the cursor already; the
pair is ordered by side (x17 left, x18 right) and the code jumps to the
pair word 115. -/
theorem root_order {im : Image} {u : MachineState} (c : CodeAt im 0x4f2c CapEngine.front)
    (pc : u.pc = TopSeek.loc 0x4f2c 44) :
    ∃ t, Steps im u (1+3) (1+3) t ∧ t.pc = TopSeek.loc 0x4f2c 115 ∧ TopSeek.Kept u t ∧
      t.getReg .x4 = u.getReg .x4 ∧
      t.getReg .x17 = (if u.getReg .x14 != 0 then u.getReg .x16 - 32 else u.getReg .x20) ∧
      t.getReg .x18 = (if u.getReg .x14 != 0 then u.getReg .x20 else u.getReg .x16 - 32) := by
  let a := TopSeek.out 0x4f2c 44 CapEngine.orient.res u
  have run : Steps im u 1 1 a :=
    CapEngine.segment c (by decide) CapEngine.orient (by decide) (by decide) pc trivial
  have ap : a.pc = TopSeek.loc 0x4f2c (if u.getReg .x14 != 0 then 48 else 45) :=
    TopSeek.branch 0x1010 0x1004 rfl (by decide) (by decide)
  have ka : TopSeek.Kept u a := TopSeek.kept rfl rfl
  have sl (i : Nat) (fit : i + 3 ≤ 259) (e : (CapEngine.front.drop i).take 3 = LowerSeek.slice i 3) :
      CodeAt im (TopSeek.loc 0x4f2c i) (LowerSeek.slice i 3) := by
    rw [← e]
    exact ShrincsGolfCandidate.S2795.Machine.Base.CodeAt.sub c i 3 (by
      rw [show CapEngine.front.length = 259 by decide +kernel]; omega)
  have minus : u.getReg .x16 + 18446744073709551584#64 = u.getReg .x16 - 32 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  by_cases side : (u.getReg .x14 != 0) = true
  · rw [if_pos side] at ap
    rw [if_pos side, if_pos side]
    have choice := ShrincsGolfCandidate.S2795.Machine.Base.symRun_reloc LowerSeek.right rfl (sl 48 (by decide) (by decide +kernel)) _ ap trivial
    exact ⟨_, run.trans choice, TopSeek.dest (x := 0x110c) rfl (by decide),
      ka.trans (TopSeek.kept rfl rfl), rfl, minus, rfl⟩
  · rw [if_neg side] at ap
    rw [if_neg side, if_neg side]
    have choice := ShrincsGolfCandidate.S2795.Machine.Base.symRun_reloc LowerSeek.left rfl (sl 45 (by decide) (by decide +kernel)) _ ap trivial
    exact ⟨_, run.trans choice, TopSeek.dest (x := 0x1118) rfl (by decide),
      ka.trans (TopSeek.kept rfl rfl), rfl, rfl, minus⟩

#print axioms root_order

#print axioms root_child_chain

end Alias29.U2752.LogCap.View
