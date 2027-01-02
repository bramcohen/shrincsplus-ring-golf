import SignStoreMenu

/-! One row of owner frames in the 2,752-byte signer's search tree.
The heap number in x8 and the byte pointer in x4 advance together.
The last row writes an owner number in place of a child link and header. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

abbrev Code := List (BitVec 32)

def common : Code :=
  [0x00922023, 0x00922223, 0x010484b3, 0x00922423, 0x010484b3, 0x02922823,
   0x02922a23, 0x011484b3, 0x02922c23, 0x011484b3, 0x00f22623, 0x00145a13,
   0x006a1a13, 0x00da0a33, 0x01422a23, 0x00023c23]

def body (leaf : Bool) : Code := common ++
  (if leaf then [0x00022823, 0x02e22423, 0x00170713]
   else [0x00741a13, 0x00da0a33, 0x01422823, 0x03223023, 0x01390933]) ++
  [0x04020213, 0x00140413]

abbrev inner.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x9) (.reg .x16))
  let e1 : E := (.bin .add e0 (.reg .x16))
  let e2 : E := (.bin .add e1 (.reg .x17))
  let e3 : E := (.bin .sll (.reg .x8) (.c 7#64))
  let e4 : E := (.bin .add e3 (.reg .x13))
  ⟨⟨{ RegFile.init with r4 := (.bin .add (.reg .x4) (.c 64#64)), r8 := (.bin .add (.reg .x8) (.c 1#64)), r9 := (.bin .add e2 (.reg .x17)), r18 := (.bin .add (.reg .x18) (.reg .x19)), r20 := e4 }, [(⟨(some (.reg .x4)), 32#64⟩, (.reg .x18)), (⟨(some (.reg .x4)), 16#64⟩, (.bin (.st .w 0) (.bin (.st .w 4) (.ld (.bin .add (.reg .x4) (.c 16#64))) (.bin .add (.bin .sll (.bin .srl (.reg .x8) (.c 1#64)) (.c 6#64)) (.reg .x13))) e4)), (⟨(some (.reg .x4)), 24#64⟩, (.c 0#64)), (⟨(some (.reg .x4)), 8#64⟩, (.bin (.st .w 4) (.bin (.st .w 0) (.ld (.bin .add (.reg .x4) (.c 8#64))) e0) (.reg .x15))), (⟨(some (.reg .x4)), 56#64⟩, (.bin (.st .w 0) (.ld (.bin .add (.reg .x4) (.c 56#64))) e2)), (⟨(some (.reg .x4)), 48#64⟩, (.bin (.st .w 4) (.bin (.st .w 0) (.ld (.bin .add (.reg .x4) (.c 48#64))) e1) e1)), (⟨(some (.reg .x4)), 0#64⟩, (.bin (.st .w 4) (.bin (.st .w 0) (.ld (.reg .x4)) (.reg .x9)) (.reg .x9)))], [.valid ⟨(some (.reg .x4)), 32#64⟩ 8, .valid ⟨(some (.reg .x4)), 16#64⟩ 4, .valid ⟨(some (.reg .x4)), 24#64⟩ 8, .valid ⟨(some (.reg .x4)), 20#64⟩ 4, .valid ⟨(some (.reg .x4)), 12#64⟩ 4, .valid ⟨(some (.reg .x4)), 56#64⟩ 4, .valid ⟨(some (.reg .x4)), 52#64⟩ 4, .valid ⟨(some (.reg .x4)), 48#64⟩ 4, .valid ⟨(some (.reg .x4)), 8#64⟩ 4, .valid ⟨(some (.reg .x4)), 4#64⟩ 4, .align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 0#64⟩ 4]⟩, (.c 0x105c#64), .fuel, 23, 23⟩
theorem inner : (symRun {} (body false) 0x1000#64 23) = some inner.res := by rfl
abbrev lastRow.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x9) (.reg .x16))
  let e1 : E := (.bin .add e0 (.reg .x16))
  let e2 : E := (.bin .add e1 (.reg .x17))
  let e3 : E := (.bin .srl (.reg .x8) (.c 1#64))
  let e4 : E := (.bin .sll e3 (.c 6#64))
  let e5 : E := (.bin .add e4 (.reg .x13))
  ⟨⟨{ RegFile.init with r4 := (.bin .add (.reg .x4) (.c 64#64)), r8 := (.bin .add (.reg .x8) (.c 1#64)), r9 := (.bin .add e2 (.reg .x17)), r14 := (.bin .add (.reg .x14) (.c 1#64)), r20 := e5 }, [(⟨(some (.reg .x4)), 40#64⟩, (.bin (.st .w 0) (.ld (.bin .add (.reg .x4) (.c 40#64))) (.reg .x14))), (⟨(some (.reg .x4)), 16#64⟩, (.bin (.st .w 0) (.bin (.st .w 4) (.ld (.bin .add (.reg .x4) (.c 16#64))) e5) (.c 0#64))), (⟨(some (.reg .x4)), 24#64⟩, (.c 0#64)), (⟨(some (.reg .x4)), 8#64⟩, (.bin (.st .w 4) (.bin (.st .w 0) (.ld (.bin .add (.reg .x4) (.c 8#64))) e0) (.reg .x15))), (⟨(some (.reg .x4)), 56#64⟩, (.bin (.st .w 0) (.ld (.bin .add (.reg .x4) (.c 56#64))) e2)), (⟨(some (.reg .x4)), 48#64⟩, (.bin (.st .w 4) (.bin (.st .w 0) (.ld (.bin .add (.reg .x4) (.c 48#64))) e1) e1)), (⟨(some (.reg .x4)), 0#64⟩, (.bin (.st .w 4) (.bin (.st .w 0) (.ld (.reg .x4)) (.reg .x9)) (.reg .x9)))], [.valid ⟨(some (.reg .x4)), 40#64⟩ 4, .valid ⟨(some (.reg .x4)), 16#64⟩ 4, .valid ⟨(some (.reg .x4)), 24#64⟩ 8, .valid ⟨(some (.reg .x4)), 20#64⟩ 4, .valid ⟨(some (.reg .x4)), 12#64⟩ 4, .valid ⟨(some (.reg .x4)), 56#64⟩ 4, .valid ⟨(some (.reg .x4)), 52#64⟩ 4, .valid ⟨(some (.reg .x4)), 48#64⟩ 4, .valid ⟨(some (.reg .x4)), 8#64⟩ 4, .valid ⟨(some (.reg .x4)), 4#64⟩ 4, .align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 0#64⟩ 4]⟩, (.c 0x1054#64), .fuel, 21, 21⟩
theorem lastRow : (symRun {} (body true) 0x1000#64 21) = some lastRow.res := by rfl

def framePtr (i : Nat) : Word := atByte (0x101000 + 64*i)

structure Cursor (i : Nat) (s : MachineState) : Prop where
  reg : s.getReg .x8 = atByte i
  ptr : s.getReg .x4 = framePtr i

/-- The entire frame allocation for the largest of the three trees.
The control block at 0x100000 (including the return link) is separate. -/
structure Fixed (s t : MachineState) : Prop where
  base : t.getReg .x2 = s.getReg .x2
  ctrl : t.getReg .x3 = s.getReg .x3
  root : t.getReg .x6 = s.getReg .x6
  mem : ∀ p : Word, p.toNat < 0x101000 ∨ 0x103000 ≤ p.toNat → t.getMem p = s.getMem p

variable {s t u : MachineState} {i n : Nat} {p : Word} {leaf : Bool}

theorem Fixed.refl (s : MachineState) : Fixed s s := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Fixed.trans (h : Fixed s t) (g : Fixed t u) : Fixed s u :=
  ⟨g.base.trans h.base, g.ctrl.trans h.ctrl, g.root.trans h.root,
    fun a ha => (g.mem a ha).trans (h.mem a ha)⟩

theorem Cursor.next (c : Cursor i s) :
    s.getReg .x8 + 1 = atByte (i+1) ∧ s.getReg .x4 + 64 = framePtr (i+1) := by
  rw [c.reg, c.ptr, framePtr, framePtr, Nat.mul_add, ← Nat.add_assoc]
  simp only [atByte, BitVec.ofNat_add]
  exact ⟨rfl,rfl⟩

theorem Cursor.ptr_nat (c : Cursor i s) (lt : i < 128) :
    (s.getReg .x4).toNat = 0x101000 + 64*i := by
  rw [c.ptr, framePtr, atByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

def bodyLen (leaf : Bool) := if leaf then 21 else 23
def offset (k : Nat) := atByte (4*k)

/-- Retain the symbolic state produced by a checked row fragment.
Relocation affects the PC alone. -/
def Effect (ws : Code) (s t : MachineState) : Prop :=
  ∃ r : Result, symRun {} ws 0x1000 ws.length = some r ∧ t = r.st.toState s t.pc

variable {im : Image}

private theorem body_run (code : CodeAt im p (body leaf)) (pc : s.pc = p)
    (c : Cursor i s) (lt : i < 128) :
    ∃ t, Steps im s (bodyLen leaf) (bodyLen leaf) t ∧
      t.pc = p + offset (bodyLen leaf) ∧ Cursor (i+1) t ∧ Fixed s t ∧ Effect (body leaf) s t := by
  have valid (k : Word) (w : Nat) (lim : k.toNat + w ≤ 64)
      (align : k.toNat % w = 0) (sz : w = 4 ∨ w = 8) :
      accessValid (s.getReg .x4 + k) w = true := by
    apply accessValid_of_nat <;> rw [BitVec.toNat_add, c.ptr_nat lt,
      Nat.mod_eq_of_lt (show 0x101000 + 64*i + k.toNat < 2^64 by omega)] <;> try unfold MEMORY_BYTES
    all_goals rcases sz with rfl|rfl <;> omega
  have away (a : Word) (ha : a.toNat < 0x101000 ∨ 0x103000 ≤ a.toNat)
      (k : Word) (small : k.toNat ≤ 56) : a ≠ s.getReg .x4 + k := by
    rintro rfl
    rw [BitVec.toNat_add, c.ptr_nat lt, Nat.mod_eq_of_lt (by omega)] at ha
    omega
  cases leaf
  · refine ⟨_, symRun_reloc inner (by decide) code s pc ?_, ?_,
      ⟨c.next.1,c.next.2⟩, ⟨rfl,rfl,rfl,?_⟩,⟨_,inner,rfl⟩⟩
    · simp only [Result.obligs, inner.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      repeat' first | constructor | exact valid _ _ (by decide) (by decide) (by decide) | (rw [c.ptr_nat lt]; omega)
    · change (0x1000 + offset 23) + (p - 0x1000) = p + offset 23
      rw [BitVec.add_comm (0x1000 : Word), BitVec.add_assoc, BitVec.add_comm 0x1000,
        BitVec.sub_add_cancel, BitVec.add_comm]
    · intro a ha
      apply memEval_frame
      simp only [inner.res, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp only [Addr.eval, E.eval] <;>
        exact away _ ha _ (by decide)
  · refine ⟨_, symRun_reloc lastRow (by decide) code s pc ?_, ?_,
      ⟨c.next.1,c.next.2⟩, ⟨rfl,rfl,rfl,?_⟩,⟨_,lastRow,rfl⟩⟩
    · simp only [Result.obligs, lastRow.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      repeat' first | constructor | exact valid _ _ (by decide) (by decide) (by decide) | (rw [c.ptr_nat lt]; omega)
    · change (0x1000 + offset 21) + (p - 0x1000) = p + offset 21
      rw [BitVec.add_comm (0x1000 : Word), BitVec.add_assoc, BitVec.add_comm 0x1000,
        BitVec.sub_add_cancel, BitVec.add_comm]
    · intro a ha
      apply memEval_frame
      simp only [lastRow.res, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp only [Addr.eval, E.eval] <;>
        exact away _ ha _ (by decide)

/-- Symbolic checks for the variable parts of each row. These instructions
only prepare registers or test the incremented heap number. -/
def Plain (ws : Code) (dest : E) : Prop :=
  allPcIndep ws = true ∧
  match symRun {} ws 0x1000 ws.length with
  | none => False
  | some r =>
    (r.steps, r.cycles, r.pc, r.st.obl, r.st.mem, r.st.regs.r2, r.st.regs.r3,
      r.st.regs.r4, r.st.regs.r6, r.st.regs.r8) =
    (ws.length, ws.length, dest, [], [], .reg .x2, .reg .x3, .reg .x4, .reg .x6, .reg .x8)

private theorem plain_run {ws : Code} {dest : E} (valid : Plain ws dest)
    (code : CodeAt im p ws) (pc : s.pc = p) (c : Cursor i s) :
    ∃ t, Steps im s ws.length ws.length t ∧
      t.pc = dest.eval s + (p - 0x1000) ∧ Cursor i t ∧ Fixed s t ∧ Effect ws s t := by
  obtain ⟨indep,e⟩ := valid
  cases run : symRun {} ws 0x1000 ws.length with
  | none => rw [run] at e; exact e.elim
  | some r =>
    rw [run] at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨k,cycles,out,obl,mem,x2,x3,x4,x6,x8⟩ := e
    have ok : r.obligs s := by rw [Result.obligs, obl]; trivial
    refine ⟨_, (symRun_reloc run indep code s pc ok).of_eq k cycles, ?_, ⟨?_,?_⟩, ⟨?_,?_,?_,?_⟩,⟨_,run,rfl⟩⟩
    · rw [SymState.toState_pc, out]; rfl
    · rw [SymState.toState_getReg, RegFile.get, x8]; exact c.reg
    · rw [SymState.toState_getReg, RegFile.get, x4]; exact c.ptr
    · rw [SymState.toState_getReg, RegFile.get, x2]; rfl
    · rw [SymState.toState_getReg, RegFile.get, x3]; rfl
    · rw [SymState.toState_getReg, RegFile.get, x6]; rfl
    · intro a _
      rw [SymState.toState_getMem, mem]; rfl

def branch (leaf : Bool) (n : Nat) : E :=
  .ite .ne (.bin .sltu (.reg .x8) (.c (atByte n))) (.c 0)
    (.c (0x1000 - offset (bodyLen leaf))) (.c 0x1008)

def test (leaf : Bool) (n : Nat) : Code :=
  [BitVec.ofNat 32 (0x43a13 + 0x100000*n), if leaf then 0xfa0a14e3 else 0xfa0a10e3]

theorem relocate (base a b : Word) :
    a + (base+b-0x1000) = base+(a+(b-0x1000)) := by
  simp only [BitVec.sub_eq_add_neg, ← BitVec.add_assoc]
  rw [BitVec.add_comm a base]

private theorem test_run (valid : Plain (test leaf n) (branch leaf n))
    (code : CodeAt im (p + offset (bodyLen leaf)) (test leaf n))
    (pc : s.pc = p + offset (bodyLen leaf)) (c : Cursor i s) (le : i ≤ n) (bound : n ≤ 128) :
    ∃ t, Steps im s 2 2 t ∧
      t.pc = (if i < n then p else p + offset (bodyLen leaf + 2)) ∧ Cursor i t ∧ Fixed s t ∧ Effect (test leaf n) s t := by
  obtain ⟨t,r,e,d,f⟩ := plain_run valid code pc c
  refine ⟨t,r, e.trans ?_,d,f⟩
  have lt : (s.getReg .x8).ult (atByte n) = true ↔ i < n := by
    rw [BitVec.ult, decide_eq_true_eq, c.reg, atByte, atByte, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [branch, E.eval, BinOp.eval, CmpOp.eval, lt]
  by_cases h : i < n
  · rw [if_pos h, if_pos h, if_pos (by decide)]
    rw [relocate]
    have eq : 0x1000 - offset (bodyLen leaf) + (offset (bodyLen leaf) - 0x1000) = 0 := by
      cases leaf <;> rfl
    rw [eq]; exact BitVec.add_zero p
  · rw [if_neg h, if_neg h, if_neg (by decide), relocate]
    cases leaf <;> rfl

/-- The checked frame writes in a row, including the state just
before each store group and just after its loop guard. -/
inductive RowTrace (leaf : Bool) (n : Nat) : Nat → Nat → MachineState → MachineState → Prop
  | nil (i : Nat) (s : MachineState) : RowTrace leaf n i 0 s s
  | cons {i m : Nat} {s t u v : MachineState} (c : Cursor i s) (lt : i < 128)
      (store : Effect (body leaf) s t) (guard : Effect (test leaf n) t u)
      (rest : RowTrace leaf n (i+1) m u v) : RowTrace leaf n i (m+1) s v

private theorem walk (left : Nat) (valid : Plain (test leaf n) (branch leaf n))
    (code : CodeAt im p (body leaf))
    (guard : CodeAt im (p + offset (bodyLen leaf)) (test leaf n))
    (pc : s.pc = if i < n then p else p + offset (bodyLen leaf + 2))
    (c : Cursor i s) (sum : i + left = n) (bound : n ≤ 128) :
    ∃ t, Steps im s ((bodyLen leaf+2)*left) ((bodyLen leaf+2)*left) t ∧
      t.pc = p + offset (bodyLen leaf + 2) ∧ Cursor n t ∧ Fixed s t ∧
      RowTrace leaf n i left s t := by
  induction left generalizing i s with
  | zero =>
    simp only [Nat.add_zero] at sum
    subst i
    simp only [Nat.mul_zero, lt_self_iff_false, if_false] at pc ⊢
    exact ⟨_,.refl s,pc,c,.refl s,.nil _ _⟩
  | succ left ih =>
    obtain ⟨t,r,q,d,f,store⟩ := body_run code (pc.trans (if_pos (by omega))) c (by omega)
    obtain ⟨u,a,b,e,g,guard⟩ := test_run valid guard q d (by omega) bound
    obtain ⟨v,x,y,z,k,trace⟩ := ih b e (by omega)
    have eq : bodyLen leaf + 2 + (bodyLen leaf+2)*left = (bodyLen leaf+2)*(left+1) := by
      rw [Nat.mul_succ, Nat.add_comm]
    exact ⟨v, ((r.trans a).trans x).of_eq eq eq, y,z, f.trans (g.trans k),
      .cons c (by omega) store guard trace⟩

structure Row where
  setup : Code
  leaf : Bool

def Row.code (r : Row) (n : Nat) : Code :=
  r.setup ++ (body r.leaf ++ test r.leaf n)

def Row.valid (r : Row) (n : Nat) : Prop :=
  Plain r.setup (.c (0x1000 + offset r.setup.length)) ∧
  Plain (test r.leaf n) (branch r.leaf n)

def Row.cost (r : Row) (i : Nat) : Nat :=
  r.setup.length + (bodyLen r.leaf + 2)*i

theorem splitCodeOn {a b : Code} (code : CodeAt im p (a ++ b)) :
    CodeAt im p a ∧ CodeAt im (p + offset a.length) b := by
  have h := CodeAt.sub code 0 a.length (by simp)
  have g := CodeAt.sub code a.length b.length (by simp)
  simp only [List.drop_zero, List.take_left, Nat.mul_zero,
    BitVec.add_zero, List.drop_left, List.take_length] at h g
  exact ⟨h,g⟩

theorem offset_add (m n : Nat) : offset (m+n) = offset m + offset n := by
  rw [offset, Nat.mul_add, atByte, BitVec.ofNat_add]
  rfl

theorem Row.run_trace_on {r : Row} (code : CodeAt im p (r.code (2*i)))
    (valid : r.valid (2*i)) (pc : s.pc = p) (c : Cursor i s) (pos : 0 < i) (lim : 2*i ≤ 128) :
    ∃ t, Steps im s (r.cost i) (r.cost i) t ∧ t.pc = p + offset (r.code (2*i)).length ∧
      Cursor (2*i) t ∧ Fixed s t ∧
      ∃ u, Effect r.setup s u ∧ RowTrace r.leaf (2*i) i i u t := by
  obtain ⟨prep,rest⟩ := splitCodeOn code
  obtain ⟨store,check⟩ := splitCodeOn rest
  have len : (body r.leaf).length = bodyLen r.leaf := by cases r.leaf <;> rfl
  rw [len] at check
  obtain ⟨u,a,b,d,e,setup⟩ := plain_run valid.1 prep pc c
  have loop : u.pc = if i < 2*i then p + offset r.setup.length
      else p + offset r.setup.length + offset (bodyLen r.leaf + 2) := by
    rw [if_pos (by omega), b, E.eval, BitVec.add_comm (0x1000 : Word), BitVec.add_assoc,
      BitVec.add_comm 0x1000, BitVec.sub_add_cancel, BitVec.add_comm]
  obtain ⟨t,g,h,j,k,trace⟩ := walk i valid.2 store check loop d (by omega) lim
  refine ⟨t,a.trans g,h.trans ?_,j,e.trans k,u,setup,trace⟩
  simp only [Row.code, List.length_append, len, show (test r.leaf (2*i)).length = 2 from rfl,
    offset_add, BitVec.add_assoc]

theorem splitCode {a b : Code} (code : CodeAt image p (a ++ b)) :
    CodeAt image p a ∧ CodeAt image (p + offset a.length) b := by
  exact splitCodeOn code

theorem Row.run_trace {r : Row} (code : CodeAt image p (r.code (2*i)))
    (valid : r.valid (2*i)) (pc : s.pc = p) (c : Cursor i s) (pos : 0 < i) (lim : 2*i ≤ 128) :
    ∃ t, Steps image s (r.cost i) (r.cost i) t ∧ t.pc = p + offset (r.code (2*i)).length ∧
      Cursor (2*i) t ∧ Fixed s t ∧
      ∃ u, Effect r.setup s u ∧ RowTrace r.leaf (2*i) i i u t := by
  exact Row.run_trace_on code valid pc c pos lim

theorem Row.run {r : Row} (code : CodeAt image p (r.code (2*i)))
    (valid : r.valid (2*i)) (pc : s.pc = p) (c : Cursor i s) (pos : 0 < i) (lim : 2*i ≤ 128) :
    ∃ t, Steps image s (r.cost i) (r.cost i) t ∧ t.pc = p + offset (r.code (2*i)).length ∧
      Cursor (2*i) t ∧ Fixed s t := by
  obtain ⟨t,a,b,d,e,_⟩ := Row.run_trace code valid pc c pos lim
  exact ⟨t,a,b,d,e⟩

#print axioms Row.run
end Alias29.U2752.Signer.Scan.Stores.Owner
