import SignRevealZero

/-! Owner opening on the 2,752-byte signer. The selector bytes pick
one of the two 32-bit links at each level. The opposite link supplies
a sibling while the selected link leads to the next record. -/

namespace Alias29.U2752.Signer.Scan.Reveal.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

def guardCode : List (BitVec 32) := [0x00071337, 0xd8030313, 0x006b0463]
def rejectCode : List (BitVec 32) := [0xfadf906f]
def halfCode : List (BitVec 32) := [0xb7414383, 0x00239393, 0x00788333, 0x0043c393, 0x007883b3]
def quarterCode : List (BitVec 32) := [0xb7c14383, 0x00239393, 0x00788333, 0x0043c393, 0x007883b3]
def saveHalf : List (BitVec 32) :=
  [0x00070337, 0x03030313, 0x01893383, 0x00733023, 0x02093383, 0x00733423, 0x02893383, 0x00733823]
def saveQuarter : List (BitVec 32) :=
  [0x00070337, 0x04830313, 0x01893383, 0x00733023, 0x02093383, 0x00733423, 0x02893383, 0x00733823]
def nonceCode : List (BitVec 32) := [0x00071337, 0xcf030313, 0x00733023]

abbrev guard.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.c 0x70d80#64) }, [], []⟩, (.ite .eq (.reg .x22) (.c 0x70d80#64) (.c 0x73c4#64) (.c 0x73c0#64)), .branch, 3, 3⟩
theorem guard : (symRun {} guardCode 0x73b4#64 3) = some guard.res := by rfl
abbrev reject.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.c 0x136c#64), .jump, 1, 1⟩
theorem reject : (symRun {} rejectCode 0x73c0#64 1) = some reject.res := by rfl
abbrev chooseH.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x2) (.c 0xfffffffffffffb70#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.un (.ld .bu 4) e1)
  let e3 : E := (.bin .sll e2 (.c 2#64))
  ⟨⟨{ RegFile.init with r6 := (.bin .add (.reg .x17) e3), r7 := (.bin .add (.reg .x17) (.bin .xor e3 (.c 4#64))) }, [], [.align8 (.reg .x2), .valid ⟨(some (.reg .x2)), 0xfffffffffffffb74#64⟩ 1]⟩, (.c 0x73d8#64), .fuel, 5, 5⟩
theorem chooseH : (symRun {} halfCode 0x73c4#64 5) = some chooseH.res := by rfl
abbrev chooseQ.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x2) (.c 0xfffffffffffffb78#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.un (.ld .bu 4) e1)
  let e3 : E := (.bin .sll e2 (.c 2#64))
  ⟨⟨{ RegFile.init with r6 := (.bin .add (.reg .x17) e3), r7 := (.bin .add (.reg .x17) (.bin .xor e3 (.c 4#64))) }, [], [.align8 (.reg .x2), .valid ⟨(some (.reg .x2)), 0xfffffffffffffb7c#64⟩ 1]⟩, (.c 0x7414#64), .fuel, 5, 5⟩
theorem chooseQ : (symRun {} quarterCode 0x7400#64 5) = some chooseQ.res := by rfl
abbrev copyH.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x18) (.c 40#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r6 := (.c 0x70030#64), r7 := e1 }, [(⟨none, 0x70040#64⟩, e1), (⟨none, 0x70038#64⟩, (.ld (.bin .add (.reg .x18) (.c 32#64)))), (⟨none, 0x70030#64⟩, (.ld (.bin .add (.reg .x18) (.c 24#64))))], [.ne ⟨(some (.reg .x18)), 40#64⟩ ⟨none, 0x70030#64⟩, .ne ⟨(some (.reg .x18)), 40#64⟩ ⟨none, 0x70038#64⟩, .valid ⟨(some (.reg .x18)), 40#64⟩ 8, .ne ⟨(some (.reg .x18)), 32#64⟩ ⟨none, 0x70030#64⟩, .valid ⟨(some (.reg .x18)), 32#64⟩ 8, .valid ⟨(some (.reg .x18)), 24#64⟩ 8]⟩, (.c 0x7400#64), .fuel, 8, 8⟩
theorem copyH : (symRun {noAlias := true} saveHalf 0x73e0#64 8) = some copyH.res := by rfl
abbrev copyQ.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x18) (.c 40#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r6 := (.c 0x70048#64), r7 := e1 }, [(⟨none, 0x70058#64⟩, e1), (⟨none, 0x70050#64⟩, (.ld (.bin .add (.reg .x18) (.c 32#64)))), (⟨none, 0x70048#64⟩, (.ld (.bin .add (.reg .x18) (.c 24#64))))], [.ne ⟨(some (.reg .x18)), 40#64⟩ ⟨none, 0x70048#64⟩, .ne ⟨(some (.reg .x18)), 40#64⟩ ⟨none, 0x70050#64⟩, .valid ⟨(some (.reg .x18)), 40#64⟩ 8, .ne ⟨(some (.reg .x18)), 32#64⟩ ⟨none, 0x70048#64⟩, .valid ⟨(some (.reg .x18)), 32#64⟩ 8, .valid ⟨(some (.reg .x18)), 24#64⟩ 8]⟩, (.c 0x743c#64), .fuel, 8, 8⟩
theorem copyQ : (symRun {noAlias := true} saveQuarter 0x741c#64 8) = some copyQ.res := by rfl
abbrev putNonce.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.c 0x70cf0#64) }, [(⟨none, 0x70cf0#64⟩, (.reg .x7))], []⟩, (.c 0x744c#64), .fuel, 3, 3⟩
theorem putNonce : (symRun {} nonceCode 0x7440#64 3) = some putNonce.res := by rfl

theorem code_at : CodeAt image 0x73b4
    (guardCode ++ rejectCode ++ halfCode ++ [0x01036883, 0x0103e903] ++ saveHalf ++
      quarterCode ++ [0x03036883, 0x0303e903] ++ saveQuarter ++ [0x0308e383] ++ nonceCode) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

inductive Row
  | half
  | quarter

namespace Row

def pc : Row → Word | half => 0x73c4 | quarter => 0x7400
def loads : Row → Word | half => 0x73d8 | quarter => 0x7414
def save : Row → Word | half => 0x73e0 | quarter => 0x741c
def next : Row → Word | half => 0x7400 | quarter => 0x743c
def slot : Row → Word | half => 0x1444 | quarter => 0x144c
def offset : Row → BitVec 12 | half => 16 | quarter => 48
def dest : Row → Nat | half => 0x70030 | quarter => 0x70048

def side (r : Row) (s : MachineState) : Bool := s.getByte r.slot == 1
def bit (r : Row) (s : MachineState) : Prop := s.getByte r.slot = 0 ∨ s.getByte r.slot = 1
def addr (r : Row) (p : Word) (b : Bool) := p + (if b then 4 else 0) + signExtend12 r.offset
def child (r : Row) (s : MachineState) (p : Word) (b : Bool) :=
  (s.getWord32 (r.addr p b)).zeroExtend 64
def chosen (r : Row) (s : MachineState) (p : Word) := r.child s p (r.side s)
def sibling (r : Row) (s : MachineState) (p : Word) := r.child s p (!r.side s)

end Row

structure Node (a : Word) : Prop where
  min : 0x80000 ≤ a.toNat
  max : a.toNat + 56 ≤ 0x1000000
  aligned : a.toNat % 8 = 0

variable {s t : MachineState} {p : Word} {r : Row}

theorem Node.link (h : Node p) (r : Row) (b : Bool) :
    accessValid (r.addr p b) 4 = true ∧ 0x80000 ≤ (alignToDword (r.addr p b)).toNat := by
  obtain ⟨lo, hi, aligned⟩ := h
  have e : (r.addr p b).toNat = p.toNat + (if b then 4 else 0) +
      (signExtend12 r.offset).toNat := by
    rw [Row.addr, BitVec.toNat_add, BitVec.toNat_add]
    cases b <;> cases r <;> simp [Row.offset, signExtend12] <;> omega
  have off : (signExtend12 r.offset).toNat = 16 ∨ (signExtend12 r.offset).toNat = 48 := by
    cases r <;> decide
  refine ⟨accessValid_of_nat _ _ ?_ ?_, ?_⟩
  · rw [e, MEMORY_BYTES]
    split <;> omega
  · rw [e]
    split <;> omega
  · rw [alignToDword_toNat, e]
    split <;> omega

def read32 (s : MachineState) (rd : Reg) (a : Word) :=
  (s.setReg rd ((s.getWord32 a).zeroExtend 64)).setPC (s.pc+4)

theorem load {rd rs : Reg} {off : BitVec 12} {a : Word}
    (op : fetch image s = some (.base (.LWU rd rs off)))
    (eq : s.getReg rs + signExtend12 off = a) (ok : accessValid a 4 = true) :
    Steps image s 1 1 (read32 s rd a) := by
  refine Steps.step op ?_ (.refl _)
  rw [classify_sound (m := .load .wu rd rs (signExtend12 off)) rfl, Micro.exec,
    eq, LoadKind.width, if_pos ok]
  rfl

theorem enter (pc : s.pc = 0x73b4) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = (if s.getReg .x22 = 0x70d80 then 0x73c4 else 0x73c0) ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x17 = s.getReg .x17 ∧ ∀ p, t.getMem p = s.getMem p := by
  have code : CodeAt image 0x73b4 guardCode := CodeAt.sub code_at 0 3 (by decide)
  refine ⟨_, symRun_sound guard code s pc True.intro, ?_, rfl, rfl, fun _ => rfl⟩
  change (if s.getReg .x22 == 0x70d80 then (0x73c4 : Word) else 0x73c0) = _
  simp only [beq_iff_eq]

theorem mismatch (pc : s.pc = 0x73b4) (miss : s.getReg .x22 ≠ 0x70d80) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = 0x136c ∧ ∀ p, t.getMem p = s.getMem p := by
  have code : CodeAt image 0x73c0 rejectCode := CodeAt.sub code_at 3 1 (by decide)
  obtain ⟨u,run,branch,_,_,mem⟩ := enter pc
  exact ⟨_, run.trans (symRun_sound reject code u (branch.trans (if_neg miss)) True.intro), rfl, mem⟩

private def shift (s : MachineState) (r : Row) := (s.getByte r.slot).zeroExtend 64 <<< (2 : Nat)

private theorem pointers (pc : s.pc = r.pc) (base : s.getReg .x2 = 0x18d0) :
    ∃ u, Steps image s 5 5 u ∧ u.pc = r.loads ∧ u.getReg .x2 = 0x18d0 ∧
      u.getReg .x6 = s.getReg .x17 + shift s r ∧ u.getReg .x7 = s.getReg .x17 + (shift s r ^^^ 4) ∧
      ∀ p, u.getMem p = s.getMem p := by
  cases r with
  | half =>
    have code : CodeAt image 0x73c4 halfCode := CodeAt.sub code_at 4 5 (by decide)
    refine ⟨_, symRun_sound chooseH code s pc ?_, rfl, base, ?_, ?_, fun _ => rfl⟩
    · simp only [Result.obligs, chooseH.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]
      decide
    all_goals
      simp only [Result.toState_getReg, chooseH.res, RegFile.get, E.eval, BinOp.eval, base]
      rfl
  | quarter =>
    have code : CodeAt image 0x7400 quarterCode := CodeAt.sub code_at 19 5 (by decide)
    refine ⟨_, symRun_sound chooseQ code s pc ?_, rfl, base, ?_, ?_, fun _ => rfl⟩
    · simp only [Result.obligs, chooseQ.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]
      decide
    all_goals
      simp only [Result.toState_getReg, chooseQ.res, RegFile.get, E.eval, BinOp.eval, base]
      rfl

private theorem offsets (b : r.bit s) :
    shift s r = (if r.side s then 4 else 0) ∧ (shift s r ^^^ 4) = (if !r.side s then 4 else 0) := by
  unfold shift Row.side
  rcases b with h|h <;> rw [h] <;> decide

private theorem links {u : MachineState} (pc : u.pc = r.loads) (base : u.getReg .x2 = 0x18d0)
    (x : u.getReg .x6 = p + shift s r) (y : u.getReg .x7 = p + (shift s r ^^^ 4))
    (mem : ∀ a, u.getMem a = s.getMem a) (b : r.bit s) (valid : Node p) :
    ∃ t, Steps image u 2 2 t ∧ t.pc = r.save ∧ t.getReg .x2 = 0x18d0 ∧
      t.getReg .x17 = r.chosen s p ∧ t.getReg .x18 = r.sibling s p ∧ ∀ a, t.getMem a = s.getMem a := by
  have first : fetch image u = some (.base (.LWU .x17 .x6 r.offset)) := by
    cases r with
    | half =>
      have code : CodeAt image 0x73d8 [0x01036883] := CodeAt.sub code_at 9 1 (by decide)
      exact (code.fetch u pc).trans rfl
    | quarter =>
      have code : CodeAt image 0x7414 [0x03036883] := CodeAt.sub code_at 24 1 (by decide)
      exact (code.fetch u pc).trans rfl
  let v := read32 u .x17 (r.addr p (r.side s))
  have mid : v.pc = r.loads + 4 := congrArg (· + 4) pc
  have last : fetch image v = some (.base (.LWU .x18 .x7 r.offset)) := by
    cases r with
    | half =>
      have code : CodeAt image 0x73dc [0x0103e903] := CodeAt.sub code_at 10 1 (by decide)
      exact (code.fetch v mid).trans rfl
    | quarter =>
      have code : CodeAt image 0x7418 [0x0303e903] := CodeAt.sub code_at 25 1 (by decide)
      exact (code.fetch v mid).trans rfl
  have a : Steps image u 1 1 v := load first (by rw [x, (offsets b).1]; rfl)
    (valid.link r (r.side s)).1
  have y' : v.getReg .x7 = p + (shift s r ^^^ 4) := y
  have c := load last (by rw [y', (offsets b).2]; rfl) (valid.link r (!r.side s)).1
  have eq (side : Bool) : (u.getWord32 (r.addr p side)).zeroExtend 64 = r.child s p side := by
    unfold Row.child MachineState.getWord32
    rw [mem]
  refine ⟨_, a.trans c, ?_, base, eq _, eq _, mem⟩
  change v.pc + 4 = _
  rw [mid]
  cases r <;> rfl

def record (s : MachineState) (p : Word) : Record :=
  ⟨s.getMem (p+24), s.getMem (p+32), s.getMem (p+40)⟩

private theorem siblingChecks (h : Node p) (r : Row) :
    p+40 ≠ atN r.dest ∧ p+40 ≠ atN r.dest+8 ∧ accessValid (p+40) 8 = true ∧
    p+32 ≠ atN r.dest ∧ accessValid (p+32) 8 = true ∧ accessValid (p+24) 8 = true := by
  obtain ⟨lo,hi,aligned⟩ := h
  have bound : r.dest + 24 ≤ 0x71000 := by cases r <;> decide
  simp only [ne_eq, BitVec.toNat_eq, accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq,
    MEMORY_BYTES, BitVec.toNat_add, atN_nat (by omega : r.dest < 2^64),
    show (40 : Word).toNat = 40 from rfl, show (32 : Word).toNat = 32 from rfl,
    show (24 : Word).toNat = 24 from rfl, show (8 : Word).toNat = 8 from rfl]
  omega

private theorem store (pc : s.pc = r.save) (base : s.getReg .x2 = 0x18d0)
    (valid : Node (s.getReg .x18)) :
    ∃ t, Steps image s 8 8 t ∧ t.pc = r.next ∧ t.getReg .x2 = 0x18d0 ∧
      t.getReg .x17 = s.getReg .x17 ∧
      ∀ a, t.getMem a =
        if a = atN r.dest+16 then s.getMem (s.getReg .x18+40)
        else if a = atN r.dest+8 then s.getMem (s.getReg .x18+32)
        else if a = atN r.dest then s.getMem (s.getReg .x18+24) else s.getMem a := by
  cases r with
  | half =>
    have code : CodeAt image 0x73e0 saveHalf := CodeAt.sub code_at 11 8 (by decide)
    exact ⟨_, symRun_sound copyH code s pc (siblingChecks valid .half), rfl, base, rfl, fun _ => rfl⟩
  | quarter =>
    have code : CodeAt image 0x741c saveQuarter := CodeAt.sub code_at 26 8 (by decide)
    exact ⟨_, symRun_sound copyQ code s pc (siblingChecks valid .quarter), rfl, base, rfl, fun _ => rfl⟩

theorem row (pc : s.pc = r.pc) (base : s.getReg .x2 = 0x18d0) (tip : s.getReg .x17 = p)
    (b : r.bit s) (valid : Node p) (adj : Node (r.sibling s p)) :
    ∃ t, Steps image s 15 15 t ∧ t.pc = r.next ∧ t.getReg .x2 = 0x18d0 ∧
      t.getReg .x17 = r.chosen s p ∧ Frame s t r.dest (r.dest+24) ∧
      Written t r.dest (record s (r.sibling s p)) := by
  obtain ⟨u,a,mid,bu,x,y,mem⟩ := pointers pc base
  rw [tip] at x y
  obtain ⟨v,c,sav,bv,sel,sib,same⟩ := links mid bu x y mem b valid
  obtain ⟨t,d,donePC,bt,pick,write⟩ := store sav bv (by rw [sib]; exact adj)
  refine ⟨_, (a.trans c).trans d, donePC, bt, pick.trans sel, ?_⟩
  obtain ⟨h8,h16,h816⟩ := distinct (atN r.dest)
  apply copied (by cases r <;> decide)
  · intro z h h' h''
    rw [write, if_neg h'', if_neg h', if_neg h, same]
  · simp only [write, if_neg h8, if_neg h16, if_neg h816, sib, same, record, ↓reduceIte, and_self]

theorem nonce (pc : s.pc = 0x743c) (base : s.getReg .x2 = 0x18d0)
    (tip : s.getReg .x17 = p) (valid : Node p) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = 0x744c ∧ t.getReg .x2 = 0x18d0 ∧
      t.getMem 0x70cf0 = (s.getWord32 (p+48)).zeroExtend 64 ∧ ∀ a, a ≠ 0x70cf0 → t.getMem a = s.getMem a := by
  have first : CodeAt image 0x743c [0x0308e383] := CodeAt.sub code_at 34 1 (by decide)
  have last : CodeAt image 0x7440 nonceCode := CodeAt.sub code_at 35 3 (by decide)
  have op : fetch image s = some (.base (.LWU .x7 .x17 48)) := (first.fetch s pc).trans rfl
  have ok : accessValid (p+48) 4 = true := by
    have h := (valid.link .quarter false).1
    change accessValid (p + 0 + 48) 4 = true at h
    rwa [show p + 0 = p from BitVec.add_zero _] at h
  have a := load op (by rw [tip]; rfl) ok
  have next : (read32 s .x7 (p+48)).pc = 0x7440 := congrArg (· + 4) pc
  have b := symRun_sound putNonce last _ next True.intro
  refine ⟨_, a.trans b, rfl, base, rfl, ?_⟩
  intro z hz
  change (if z = 0x70cf0 then (s.getWord32 (p+48)).zeroExtend 64 else s.getMem z) = _
  exact if_neg hz

#print axioms mismatch
#print axioms row
#print axioms nonce
end Alias29.U2752.Signer.Scan.Reveal.Opening
