import SignLogKeys2752
import SignLogTransport2752
import SignHistoryReads

/-!
The redesign's history check (`docs/reduction/FSOwnerImage2752.md` §2), on `SignerLog.image`.

The row test and the pair load at `0x1384`–`0x13b4` are the installed signer's words
(`SignLogTransport2752.codeAt`), the `and` at `0x13b8` too, and `0x13bc` now jumps to the log
check (`Keys.replay`). So from successful coordinates the run reaches `restore_target` exactly when
`PhysSelect.excluded fs p` (bitmap or log), and otherwise the paid prologue at `0x13c0` with the
row, pair and bit registers of the installed `Bitmap.Checked`.

* `check'`: the redesign `Bitmap.check_run`.
* `select'`, `select'_some`, `kind_skip`: `(pick mark a).filter (¬ excluded fs ·)`, and its
  agreement with `PhysSelect.kind`: `kind mark fs a = .skip ↔ select' mark fs a = none`.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.History
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
open Alias29.U2752.Signer.Scan.Bitmap (addr3 addr2 mask addr3_bounds addr2_bounds addr2_nat
  Indices inv mem touched rowCode pairCode rowSetup rowTest pairSetup row_at row_load row_branch
  pair_at pair_load)
open Alias29.U2752.SignerLog.Keys (LogInv Carries replay kindOf_skip excluded_iff)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

abbrev im : Image := Alias29.U2752.SignerLog.image

variable {s t : MachineState} {p : Place} {fs : History Place}

/-! ### The installed words, on the redesign image -/

theorem row_at' : CodeAt im 0x1384 rowCode := Alias29.U2752.SignerLog.codeAt row_at (by decide)
theorem row_load' : CodeAt im 0x138c [0x00094303] :=
  Alias29.U2752.SignerLog.codeAt row_load (by decide)
theorem row_branch' : CodeAt im 0x1390 [0xe80318e3] :=
  Alias29.U2752.SignerLog.codeAt row_branch (by decide)
theorem pair_at' : CodeAt im 0x1394 pairCode := Alias29.U2752.SignerLog.codeAt pair_at (by decide)
theorem pair_load' : CodeAt im 0x13b4 [0x0009c303] :=
  Alias29.U2752.SignerLog.codeAt pair_load (by decide)
theorem and_at' : CodeAt im 0x13b8 [0x01437333] :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-- `and x6, x6, x20`. -/
def andRes : Result := (symRun {} [0x01437333] 0x13b8 1).get (by decide)

theorem and_run : symRun {} [0x01437333] 0x13b8 1 = some andRes := (Option.some_get _).symm

/-! ### Copies of the installed read lemmas (private on `main`) -/

theorem setup3 (c : Indices s p) : (rowSetup.res.toState s).getReg .x18 = addr3 p := by
  change s.getReg .x12 + 0x58000#64 = _
  rw [c.row, addr3, BitVec.ofNat_add, BitVec.add_comm]

theorem setup2 (c : Indices s p) :
    (pairSetup.res.toState s).getReg .x19 = addr2 p ∧
      (pairSetup.res.toState s).getReg .x20 = mask p := by
  constructor
  · change (s.getReg .x12 <<< (6:ℕ)) + 0x59000#64 + (s.getReg .x13 >>> (3:ℕ)) = _
    rw [c.row, c.slot]
    apply BitVec.eq_of_toNat_eq
    rw [addr2_nat, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft,
        BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  · change 1#64 <<< ((s.getReg .x13 &&& 7#64).toNat % 64) = _
    have bits : (s.getReg .x13 &&& 7#64).toNat = p.2.2.1.val % 8 := by
      rw [BitVec.toNat_and, c.slot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact Nat.and_two_pow_sub_one_eq_mod _ 3
    rw [bits, Nat.mod_eq_of_lt (by omega : p.2.2.1.val % 8 < 64)]
    rfl

def readAt (s : MachineState) (a : Word) :=
  (s.setReg .x6 ((s.getByte a).zeroExtend 64)).setPC (s.pc + 4)

theorem readAt_step {r : Reg} {a : Word}
    (op : fetch im s = some (.base (.LBU .x6 r 0)))
    (reg : s.getReg r = a) (ha : a.toNat < MEMORY_BYTES) :
    Steps im s 1 1 (readAt s a) := by
  have eq : s.getReg r + signExtend12 0 = a := by
    rw [reg, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
  have valid := accessValid_of_nat a 1 ha (Nat.mod_one _)
  rw [← eq] at valid
  have run := Steps.of_lbu op valid
  rw [eq] at run
  exact run

theorem readAt_keep (s : MachineState) (a : Word) : RegsPreserved touched s (readAt s a) := by
  intro r hr
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem readAt_mem (s : MachineState) (a x : Word) : (readAt s a).getMem x = s.getMem x := rfl

/-! ### The check -/

/-- **The redesign history check.** -/
theorem check' (pc : s.pc = 0x1384) (c : Indices s p) (ok : inv fs (mem s)) (log : LogInv fs s)
    (col : s.getReg .x16 = BitVec.ofNat 64 p.2.1.val) (low : (s.getMem 4160#64).toNat % 512 = p.1.val) :
    ∃ t k, Steps im s k k t ∧ k ≤ 192 ∧
      ((Uniform2752.PhysSelect.excluded fs p ∧ t.pc = 0x1220#64) ∨
        (¬ Uniform2752.PhysSelect.excluded fs p ∧ t.pc = 0x13c0#64 ∧ t.getReg .x18 = addr3 p ∧
          t.getReg .x19 = addr2 p ∧ t.getReg .x20 = mask p)) ∧
      RegsPreserved (touched ++ Log.clob) s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have blk := Alias29.U2752.Signer.Scan.Bitmap.blocked ok p
  -- the row test
  let u := rowSetup.res.toState s
  let b := readAt u (addr3 p)
  have first : Steps im s 2 2 u := symRun_sound rowSetup row_at' s pc (by trivial)
  have byte : Steps im u 1 1 b := readAt_step (r := .x18)
    ((row_load'.fetch u rfl).trans rfl) (setup3 c) ((addr3_bounds p).2.trans (by decide))
  have last : Steps im b 1 1 (rowTest.res.toState b) := symRun_sound rowTest row_branch' b rfl
    (by trivial)
  have keep1 : RegsPreserved touched s (rowTest.res.toState b) := by
    have before : RegsPreserved touched s u :=
      SymState.regsPreserved (st := rowSetup.res.st) (by decide) s _
    intro r hr
    have after : RegsPreserved touched b (rowTest.res.toState b) :=
      SymState.regsPreserved (st := rowTest.res.st) (by decide) b _
    exact (after r hr).trans ((readAt_keep u _ r hr).trans (before r hr))
  have mem1 : ∀ x, (rowTest.res.toState b).getMem x = s.getMem x := fun _ => rfl
  have rowpc : (rowTest.res.toState b).pc =
      if (s.getByte (addr3 p)).zeroExtend 64 ≠ 0 then 0x1220 else 0x1394 := by
    change (if (b.getReg .x6 != 0) then 0x1220#64 else 0x1394#64) = _
    change (if (((u.getByte (addr3 p)).zeroExtend 64) != 0) then 0x1220#64 else 0x1394#64) = _
    simp only [bne_iff_ne, ne_eq]
    rfl
  by_cases hit : (s.getByte (addr3 p)).zeroExtend 64 ≠ 0
  · rw [if_pos hit] at rowpc
    have ex : Uniform2752.PhysSelect.excluded fs p := (excluded_iff fs p).mpr (.inl (blk.mpr (.inl hit)))
    refine ⟨_, 4, (first.trans byte).trans last, by omega, .inl ⟨ex, rowpc⟩, fun r hr => ?_, mem1⟩
    exact keep1 r (fun h => hr (List.mem_append_left _ h))
  rw [if_neg hit] at rowpc
  -- the pair load and the `and`
  set v := rowTest.res.toState b with hv
  have cv : Indices v p := ⟨(keep1 .x12 (by decide)).trans c.row, (keep1 .x13 (by decide)).trans c.slot⟩
  let u2 := pairSetup.res.toState v
  let b2 := readAt u2 (addr2 p)
  have first2 : Steps im v 8 8 u2 := symRun_sound pairSetup pair_at' v rowpc (by trivial)
  have byte2 : Steps im u2 1 1 b2 := readAt_step (r := .x19)
    ((pair_load'.fetch u2 rfl).trans rfl) (setup2 cv).1 ((addr2_bounds p).2.trans (by decide))
  have andS : Steps im b2 1 1 (andRes.toState b2) := symRun_sound and_run and_at' b2 rfl (by trivial)
  set w := andRes.toState b2 with hw
  have wpc : w.pc = 0x13bc := rfl
  have keep2 : RegsPreserved touched v w := by
    have before : RegsPreserved touched v u2 :=
      SymState.regsPreserved (st := pairSetup.res.st) (by decide) v _
    intro r hr
    have after : RegsPreserved touched b2 w := by
      intro r hr; cases r <;> first | rfl | exact absurd hr (by decide)
    exact (after r hr).trans ((readAt_keep u2 _ r hr).trans (before r hr))
  have (repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)); try rfl) : ∀ x, w.getMem x = s.getMem x := fun _ => rfl
  have x6 : w.getReg .x6 = (s.getByte (addr2 p)).zeroExtend 64 &&& mask p := by
    change (b2.getReg .x6 &&& b2.getReg .x20) = _
    have m20 : b2.getReg .x20 = mask p := (setup2 cv).2
    rw [m20]
    rfl
  have bit : w.getReg .x6 ≠ 0 ↔ Uniform2752.Digest.blocked fs p := by
    rw [x6, blk]
    exact ⟨Or.inr, fun h => h.resolve_left hit⟩
  have full : ∀ r, r ∉ touched → w.getReg r = s.getReg r := fun r hr =>
    (keep2 r hr).trans (keep1 r hr)
  have logw : LogInv fs w := ⟨log.small, by unfold Log.count; rw [(repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)); try rfl)]; exact log.count,
    fun i hi => by unfold Log.entry; rw [(repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)); try rfl)]; exact log.entries i hi⟩
  have carw : Carries w p := ⟨(full .x12 (by decide)).trans c.row,
    (full .x13 (by decide)).trans c.slot, (full .x16 (by decide)).trans col, by rw [(repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)); try rfl)]; exact low⟩
  obtain ⟨t, k, st, kb, out, rr, _, mm⟩ := replay wpc logw carw bit
  have path : Steps im s (4 + 10 + k) (4 + 10 + k) t :=
    (((first.trans byte).trans last).trans ((first2.trans byte2).trans andS)).trans st |>.of_eq
      (by omega) (by omega)
  have regs : RegsPreserved (touched ++ Log.clob) s t := by
    intro r hr
    rw [rr r (fun h => hr (List.mem_append_right _ h)), full r (fun h => hr (List.mem_append_left _ h))]
  refine ⟨t, 14 + k, path.of_eq (by omega) (by omega), by omega, ?_, regs,
    fun a => (mm a).trans ((repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)); try rfl) a)⟩
  rcases out with ⟨sk, tp⟩ | ⟨sk, tp⟩
  · exact .inl ⟨(kindOf_skip fs p).mp sk, tp⟩
  · have w18 : w.getReg .x18 = addr3 p :=
      (show w.getReg .x18 = u.getReg .x18 from rfl).trans (setup3 c)
    have w19 : w.getReg .x19 = addr2 p :=
      (show w.getReg .x19 = u2.getReg .x19 from rfl).trans (setup2 cv).1
    have w20 : w.getReg .x20 = mask p :=
      (show w.getReg .x20 = u2.getReg .x20 from rfl).trans (setup2 cv).2
    exact .inr ⟨fun h => sk ((kindOf_skip fs p).mpr h), tp, (rr .x18 (by decide)).trans w18,
      (rr .x19 (by decide)).trans w19, (rr .x20 (by decide)).trans w20⟩

open Classical in
/-- The redesign's selection: the picked place unless it is excluded (bitmap or log). -/
noncomputable def select' (mark : Uniform2752.Digest.Mark) (fs : History Place) (a : BitVec 256) :
    Option Place :=
  (Uniform2752.Digest.pick mark a).filter (fun p => decide (¬ Uniform2752.PhysSelect.excluded fs p))

open Classical in
theorem select'_some (mark : Uniform2752.Digest.Mark) (fs : History Place) (a : BitVec 256)
    (p : Place) : select' mark fs a = some p ↔
      Uniform2752.Digest.pick mark a = some p ∧ ¬ Uniform2752.PhysSelect.excluded fs p := by
  unfold select'
  cases h : Uniform2752.Digest.pick mark a with
  | none => simp
  | some q =>
    by_cases e : Uniform2752.PhysSelect.excluded fs q
    · rw [show Option.filter (fun p => decide (¬ Uniform2752.PhysSelect.excluded fs p)) (some q) =
          none by simp [Option.filter, e]]
      constructor
      · intro h'; cases h'
      · rintro ⟨hq, ne⟩; cases hq; exact absurd e ne
    · rw [show Option.filter (fun p => decide (¬ Uniform2752.PhysSelect.excluded fs p)) (some q) =
          some q by simp [Option.filter, e]]
      constructor
      · intro h'; cases h'; exact ⟨rfl, e⟩
      · rintro ⟨hq, _⟩; cases hq; rfl

/-- **The selector agrees with the redesign's `kind`**: a digest is skipped exactly when
`select'` gives nothing. -/
theorem kind_skip (mark : Uniform2752.Digest.Mark) (fs : History Place) (a : BitVec 256) :
    Uniform2752.PhysSelect.kind mark fs a = .skip ↔ select' mark fs a = none := by
  unfold Uniform2752.PhysSelect.kind
  cases h : Uniform2752.Digest.pick mark a with
  | none => simp [select', h]
  | some q =>
    simp only
    rw [kindOf_skip]
    constructor
    · intro e
      cases s : select' mark fs a with
      | none => rfl
      | some r =>
        obtain ⟨hp, ne⟩ := (select'_some mark fs a r).mp s
        rw [h] at hp; cases hp; exact absurd e ne
    · intro n
      by_contra e
      have := (select'_some mark fs a q).mpr ⟨h, e⟩
      rw [n] at this; cases this

#print axioms check'
#print axioms select'_some
#print axioms kind_skip

end Alias29.U2752.SignerLog.History
