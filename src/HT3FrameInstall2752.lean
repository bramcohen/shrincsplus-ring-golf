import HT3FrameRows2752

/-! The common list layout and the two header paths of the HT3 heap.
All memory equations retain the old halves of partially written words. -/
namespace Alias29.U2752.HT3.Frames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 850000

abbrev install.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x18) (.c 5#64))
  let e1 : E := (.bin .add (.reg .x9) e0)
  let e2 : E := (.bin .add e1 e0)
  let e3 : E := (.bin .sll (.reg .x18) (.c 2#64))
  let e4 : E := (.bin .add e2 e3)
  let e5 : E := (.bin .srl (.reg .x8) (.c 1#64))
  let e6 : E := (.bin .sll e5 (.c 6#64))
  let e7 : E := (.bin .add e6 (.c 0x92000#64))
  ⟨⟨{ RegFile.init with r9 := (.bin .add e4 e3), r19 := e7, r20 := (.c 0x92000#64) }, [(⟨(some (.reg .x4)), 24#64⟩, (.c 0#64)), (⟨(some (.reg .x4)), 16#64⟩, (.bin (.st .w 4) (.ld (.bin .add (.reg .x4) (.c 16#64))) e7)), (⟨(some (.reg .x4)), 56#64⟩, (.bin (.st .w 0) (.ld (.bin .add (.reg .x4) (.c 56#64))) e4)), (⟨(some (.reg .x4)), 48#64⟩, (.bin (.st .w 4) (.bin (.st .w 0) (.ld (.bin .add (.reg .x4) (.c 48#64))) e2) e2)), (⟨(some (.reg .x4)), 8#64⟩, (.bin (.st .w 4) (.bin (.st .w 0) (.ld (.bin .add (.reg .x4) (.c 8#64))) e1) (.reg .x17))), (⟨(some (.reg .x4)), 0#64⟩, (.bin (.st .w 4) (.bin (.st .w 0) (.ld (.reg .x4)) (.reg .x9)) (.reg .x9)))], [.valid ⟨(some (.reg .x4)), 24#64⟩ 8, .valid ⟨(some (.reg .x4)), 20#64⟩ 4, .valid ⟨(some (.reg .x4)), 56#64⟩ 4, .valid ⟨(some (.reg .x4)), 52#64⟩ 4, .valid ⟨(some (.reg .x4)), 48#64⟩ 4, .valid ⟨(some (.reg .x4)), 12#64⟩ 4, .valid ⟨(some (.reg .x4)), 8#64⟩ 4, .valid ⟨(some (.reg .x4)), 4#64⟩ 4, .align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 0#64⟩ 4]⟩, (.ite .eq (.reg .x17) (.c 0#64) (.c 0x119c#64) (.c 0x1170#64)), .branch, 20, 20⟩
theorem install : (symRun {} (part 72 20) (pc 72) 20) = some install.res := by rfl
abbrev parentNode.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r19 := (.bin .or (.bin .or (.bin .sll (.bin .sub (.reg .x8) (.reg .x13)) (.c 16#64)) (.bin .sll (.reg .x14) (.c 28#64))) (.c 0x3200#64)), r20 := (.c 0x3200#64) }, [(⟨(some (.reg .x4)), 16#64⟩, (.bin (.st .w 0) (.ld (.bin .add (.reg .x4) (.c 16#64))) (.bin .add (.bin .sll (.reg .x8) (.c 7#64)) (.reg .x20))))], [.align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 16#64⟩ 4]⟩, (.c 0x11d4#64), .jump, 11, 11⟩
theorem parentNode : (symRun {} (part 92 11) (pc 92) 11) = some parentNode.res := by rfl
abbrev tip.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r19 := (.bin .sub (.reg .x8) (.reg .x13)), r20 := (.c 0x200#64) }, [(⟨(some (.reg .x4)), 16#64⟩, (.bin (.st .w 0) (.ld (.bin .add (.reg .x4) (.c 16#64))) (.c 0#64)))], [.align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 16#64⟩ 4]⟩, (.ite .geu (.reg .x8) (.c 0x200#64) (.c 0x11b0#64) (.c 0x11ac#64)), .branch, 4, 4⟩
theorem tip : (symRun {} (part 103 4) (pc 103) 4) = some tip.res := by rfl
abbrev short.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r19 := (.bin .add (.reg .x8) (.c 0xffffffffffffff9c#64)) }, [], []⟩, (.c 0x11b0#64), .fuel, 1, 1⟩
theorem short : (symRun {} (part 107 1) (pc 107) 1) = some short.res := by rfl
abbrev triples.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r19 := (.bin .or (.bin .sll (.reg .x19) (.c 16#64)) (.c 0x3100#64)), r20 := (.c 0x3100#64), r21 := (.c 0x80000#64) }, [(⟨(some (.reg .x4)), 40#64⟩, (.bin (.st .w 0) (.ld (.bin .add (.reg .x4) (.c 40#64))) (.bin .add (.bin .mul (.c 72#64) (.reg .x19)) (.c 0x80000#64))))], [.align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 40#64⟩ 4]⟩, (.c 0x11d4#64), .fuel, 9, 12⟩
theorem triples : (symRun {} (part 108 9) (pc 108) 9) = some triples.res := by rfl
abbrev closeRow.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x8) (.c 1#64))
  let e1 : E := (.bin .sltu e0 (.c 0x338#64))
  ⟨⟨{ RegFile.init with r4 := (.bin .add (.reg .x4) (.c 64#64)), r8 := e0, r19 := e1 }, [(⟨(some (.reg .x4)), 32#64⟩, (.reg .x19))], [.valid ⟨(some (.reg .x4)), 32#64⟩ 8]⟩, (.ite .ne e1 (.c 0#64) (.c 0x101c#64) (.c 0x11e8#64)), .branch, 5, 5⟩
theorem closeRow : (symRun {} (part 117 5) (pc 117) 5) = some closeRow.res := by rfl

abbrev w (n : Nat) := BitVec.ofNat 64 n
def addr (j : Nat) := w (0x92000 + 64*j)
def limit (j : Nat) (p : Word) := p + (w (capacity j) <<< (5 : Nat))
def output (j : Nat) (p : Word) := limit j p + (w (capacity j) <<< (5 : Nat))
def stop (j : Nat) (p : Word) := output j p + (w (capacity j) <<< (2 : Nat))
def advance (j : Nat) (p : Word) := stop j p + (w (capacity j) <<< (2 : Nat))
def low (old value : Word) := replaceWord32 old 0 (value.truncate 32)
def high (old value : Word) := replaceWord32 old 1 (value.truncate 32)

/-- Each frame starts with equal START and END, then LIMIT and MOD.
PARENT is the high half of the third word. STEP and CUR start at zero.
The output list starts with equal OUT and USED, followed by STOP. -/
def common (j : Nat) (p off old : Word) : Word :=
  if off = 24#64 then 0
  else if off = 16#64 then high old (((w j >>> (1 : Nat)) <<< (6 : Nat)) + 0x92000)
  else if off = 56#64 then low old (stop j p)
  else if off = 48#64 then high (low old (output j p)) (output j p)
  else if off = 8#64 then high (low old (limit j p)) (w (modulus j))
  else if off = 0#64 then high (low old p) p
  else old

variable {s t u : MachineState} {j : Nat} {p first level : Word}

theorem addr_nat (hj : j ≤ 824) : (addr j).toNat = 0x92000 + 64*j := by
  exact bv_ofNat_toNat_of_lt (by omega)

private theorem valid (hj : j < 824) {a : Word} (ha : a = addr j)
    (off : Word) (k : Nat) (ho : off.toNat + k ≤ 64) (hk : k = 4 ∨ k = 8)
    (al : off.toNat % k = 0) : accessValid (a + off) k = true := by
  simp only [accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq,
    ha, BitVec.toNat_add, addr_nat (Nat.le_of_lt hj)]
  rcases hk with rfl | rfl <;> omega

private theorem aligned (hj : j < 824) {a : Word} (ha : a = addr j) : a.toNat % 8 = 0 := by
  rw [ha,addr_nat (Nat.le_of_lt hj)]
  omega

private theorem common_mem (base : s.getReg .x4 = addr j) (ix : s.getReg .x8 = w j)
    (ptr : s.getReg .x9 = p) (m : s.getReg .x17 = w (modulus j))
    (cap : s.getReg .x18 = w (capacity j)) (off : Word) :
    (install.res.toState s).getMem (addr j + off) =
      common j p off (s.getMem (addr j + off)) := by
  simp only [Result.toState_getMem, install.res, memEval_cons, memEval_nil, Addr.eval, E.eval,
    BinOp.eval, base, ix, ptr, m, cap, BitVec.add_right_inj]
  unfold common
  split_ifs <;> first | rfl | (subst off; rfl) | (subst off; rw [BitVec.add_zero]; rfl)

/-- At index 412 the initializer switches from joins to leaves. -/
private theorem zero : ∀ i : Fin 824, w (modulus i.val) = 0 ↔ 412 ≤ i.val := by
  decide +kernel

theorem install_steps (hp : s.pc = pc 72) (hj : j < 824) (base : s.getReg .x4 = addr j)
    (m : s.getReg .x17 = w (modulus j)) :
    Steps program s 20 20 (install.res.toState s) ∧
    (install.res.toState s).pc = if j < 412 then pc 92 else pc 103 := by
  have ok : install.res.obligs s := by
    simp only [Result.obligs, install.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,aligned hj base,?_⟩
    all_goals exact valid hj base _ _ (by decide) (by decide) (by decide)
  refine ⟨symRun_sound install (here 72 20 (by decide)) s hp ok, ?_⟩
  change (if (s.getReg .x17 == 0) then pc 103 else pc 92) = _
  have z : w (modulus j) = 0 ↔ 412 ≤ j := zero ⟨j,hj⟩
  simp only [m, beq_iff_eq, z]
  split_ifs <;> first | rfl | omega

/-- Deep leaves precede shallow leaves in the triples buffer. -/
def leaf (j : Nat) (first : Word) :=
  if j < 512 then w j + (-100#64) else w j - first

def header (j : Nat) (first level : Word) : Word :=
  if j < 412 then ((w j - first) <<< (16 : Nat)) ||| (level <<< (28 : Nat)) ||| 0x3200
  else (leaf j first <<< (16 : Nat)) ||| 0x3100

def links (j : Nat) (first off old : Word) : Word :=
  if j < 412 then
    if off = 16#64 then low old ((w j <<< (7 : Nat)) + 0x92000) else old
  else if off = 40#64 then low old (72 * leaf j first + 0x80000)
  else if off = 16#64 then low old 0 else old

private theorem tip_position (hp : s.pc = pc 103) (hj : j < 824) (base : s.getReg .x4 = addr j)
    (ix : s.getReg .x8 = w j) (head : s.getReg .x13 = first) :
    ∃ t k, Steps program s k k t ∧ k ≤ 5 ∧ t.pc = pc 108 ∧
      t.getReg .x19 = leaf j first ∧ RegsPreserved [.x19,.x20] s t ∧
      ∀ off : Word, t.getMem (addr j + off) =
        if off = 16#64 then low (s.getMem (addr j + off)) 0 else s.getMem (addr j + off) := by
  let u := tip.res.toState s
  have ok : tip.res.obligs s :=
    ⟨aligned hj base, valid hj base 16 4 (by decide) (by decide) (by decide)⟩
  have run : Steps program s 4 4 u := symRun_sound tip (here 103 4 (by decide)) s hp ok
  have next : u.pc = if j < 512 then pc 107 else pc 108 := by
    change (if !(s.getReg .x8).ult 512#64 then pc 108 else pc 107) = _
    rw [ix, BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (512#64).toNat = 512 by rfl]
    by_cases small : j < 512 <;> simp [small]
  have mem (off : Word) : u.getMem (addr j + off) =
      if off = 16#64 then low (s.getMem (addr j + off)) 0 else s.getMem (addr j + off) := by
    simp only [u, Result.toState_getMem, tip.res, memEval_cons, memEval_nil, Addr.eval, E.eval,
      BinOp.eval, base, BitVec.add_right_inj]
    split_ifs <;> first | rfl | (subst off; rfl)
  by_cases small : j < 512
  · rw [if_pos small] at next
    have last : Steps program u 1 1 (short.res.toState u) :=
      symRun_sound short (here 107 1 (by decide)) u next True.intro
    refine ⟨_,_,run.trans last, by decide,rfl,?_,?_,mem⟩
    · change s.getReg .x8 + (-100#64) = _
      rw [ix, leaf, if_pos small]
    · intro r hr
      cases r <;> first | exact absurd hr (by decide) | rfl
  · rw [if_neg small] at next
    refine ⟨_,_,run,by decide,next,?_,SymState.regsPreserved (st := tip.res.st) rfl s _,mem⟩
    change s.getReg .x8 - s.getReg .x13 = _
    rw [ix, head, leaf, if_neg small]

private theorem link_steps (hp : s.pc = if j < 412 then pc 92 else pc 103) (hj : j < 824)
    (base : s.getReg .x4 = addr j) (ix : s.getReg .x8 = w j) (head : s.getReg .x13 = first)
    (lev : s.getReg .x14 = level) (ram : s.getReg .x20 = 0x92000) :
    ∃ t k c, Steps program s k c t ∧ k ≤ c ∧ c ≤ 17 ∧ t.pc = pc 117 ∧
      t.getReg .x19 = header j first level ∧ RegsPreserved [.x19,.x20,.x21] s t ∧
      ∀ off : Word, t.getMem (addr j + off) = links j first off (s.getMem (addr j + off)) := by
  by_cases inner : j < 412
  · rw [if_pos inner] at hp
    have ok : parentNode.res.obligs s :=
      ⟨aligned hj base, valid hj base 16 4 (by decide) (by decide) (by decide)⟩
    have run : Steps program s 11 11 (parentNode.res.toState s) :=
      symRun_sound parentNode (here 92 11 (by decide)) s hp ok
    refine ⟨_,_,_,run,le_rfl,by decide,rfl,?_,SymState.regsPreserved
      (st := parentNode.res.st) rfl s _,?_⟩
    · change ((s.getReg .x8 - s.getReg .x13) <<< (16 : Nat)) |||
        (s.getReg .x14 <<< (28 : Nat)) ||| 0x3200 = _
      rw [ix, head, lev, header, if_pos inner]
    · intro off
      simp only [Result.toState_getMem, parentNode.res, memEval_cons, memEval_nil,
        Addr.eval, E.eval, BinOp.eval, base, ix, ram, BitVec.add_right_inj, links, if_pos inner]
      split_ifs <;> first | rfl | (subst off; rfl)
  · rw [if_neg inner] at hp
    obtain ⟨u,k,start,bound,up,pos,regs,mem⟩ := tip_position hp hj base ix head
    have ub := (regs .x4 (by decide)).trans base
    have ok : triples.res.obligs u :=
      ⟨aligned hj ub, valid hj ub 40 4 (by decide) (by decide) (by decide)⟩
    have run : Steps program u 9 12 (triples.res.toState u) :=
      symRun_sound triples (here 108 9 (by decide)) u up ok
    refine ⟨_,_,_,start.trans run,by omega,by omega,rfl,?_,?_,?_⟩
    · change (u.getReg .x19 <<< (16 : Nat)) ||| 0x3100 = _
      rw [pos, header, if_neg inner]
    · intro r hr
      exact (SymState.regsPreserved (st := triples.res.st) (clob := [.x19,.x20,.x21])
        rfl u _ r hr).trans (regs r (by simp at hr ⊢; tauto))
    · intro off
      simp only [Result.toState_getMem, triples.res, memEval_cons, memEval_nil,
        Addr.eval, E.eval, BinOp.eval, ub, pos, BitVec.add_right_inj, links, if_neg inner]
      simp only [mem]
      by_cases fresh : off = 40#64
      · subst off; rfl
      · simp only [if_neg fresh]

/-- The exact replacement for a doubleword at an arbitrary offset. -/
def word (j : Nat) (p first level off old : Word) : Word :=
  if off = 32#64 then header j first level else links j first off (common j p off old)

def nextPC (j : Nat) := if j < 824 then pc 7 else pc 122

theorem installRow (hp : s.pc = pc 72) (hj : j < 824) (base : s.getReg .x4 = addr j)
    (ix : s.getReg .x8 = w j) (ptr : s.getReg .x9 = p) (head : s.getReg .x13 = first)
    (lev : s.getReg .x14 = level) (m : s.getReg .x17 = w (modulus j))
    (cap : s.getReg .x18 = w (capacity j)) :
    ∃ t k c, Steps program s k c t ∧ k ≤ c ∧ c ≤ 42 ∧ t.pc = nextPC (j+1) ∧
      t.getReg .x4 = addr (j+1) ∧ t.getReg .x8 = w (j+1) ∧ t.getReg .x9 = advance j p ∧
      RegsPreserved [.x4,.x8,.x9,.x19,.x20,.x21] s t ∧
      ∀ off : Word, t.getMem (addr j + off) = word j p first level off (s.getMem (addr j + off)) := by
  obtain ⟨start,up⟩ := install_steps hp hj base m
  let u := install.res.toState s
  have more : u.getReg .x9 = advance j p := by
    simp only [u, Result.toState_getReg, install.res, RegFile.get, E.eval, BinOp.eval, ptr, cap]
    rfl
  obtain ⟨v,k,c,run,kn,cn,vp,hdr,regs,mem⟩ := link_steps up hj base ix head lev rfl
  have vb := (regs .x4 (by decide)).trans base
  have vi := (regs .x8 (by decide)).trans ix
  have plus : v.getReg .x8 + 1 = w (j+1) := by rw [vi]; exact bv_ofNat_add _ 1
  have ok : closeRow.res.obligs v := valid hj vb 32 8 (by decide) (by decide) (by decide)
  have last : Steps program v 5 5 (closeRow.res.toState v) :=
    symRun_sound closeRow (here 117 5 (by decide)) v vp ok
  refine ⟨_,_,_,start.trans (run.trans last),by omega,by omega,?_,?_,plus,
    (regs .x9 (by decide)).trans more,?_,?_⟩
  · change (if ((if (v.getReg .x8 + 1).ult 824#64 then 1#64 else 0#64) != 0)
      then pc 7 else pc 122) = _
    rw [plus, BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (824#64).toNat = 824 by rfl]
    by_cases small : j+1 < 824 <;> simp [nextPC,small]
  · change v.getReg .x4 + 64 = _
    rw [vb, addr, addr, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]
    exact bv_ofNat_add _ _
  · intro r hr
    refine (SymState.regsPreserved (st := closeRow.res.st)
      (clob := [.x4,.x8,.x9,.x19,.x20,.x21]) rfl v _ r hr).trans ?_
    rw [regs _ (by simp at hr ⊢; tauto)]
    exact SymState.regsPreserved (st := install.res.st)
      (clob := [.x4,.x8,.x9,.x19,.x20,.x21]) rfl s _ r hr
  · intro off
    simp only [Result.toState_getMem, closeRow.res, memEval_cons, memEval_nil,
      Addr.eval, E.eval, vb, hdr, BitVec.add_right_inj, word]
    rw [mem,common_mem base ix ptr m cap]

#print axioms installRow
end Alias29.U2752.HT3.Frames
