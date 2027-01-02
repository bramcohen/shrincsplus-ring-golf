import SignLowerRows

/-! Common frame fields, child and triple links, and the final
header store. The headers and short-tip offsets depend on the layer. -/
namespace Alias29.U2752.LowerFrames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer (image)
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

variable {s t : MachineState} {l : Layer} {j : Nat} {p first level : Word}

def base (j : Nat) := 0x92000 + 64*j
def addr (j : Nat) := w (base j)
def limit (l : Layer) (j : Nat) (p : Word) := p + (w (capacity l j) <<< (5 : Nat))
def output (l : Layer) (j : Nat) (p : Word) := limit l j p + (w (capacity l j) <<< (5 : Nat))
def stop (l : Layer) (j : Nat) (p : Word) := output l j p + (w (capacity l j) <<< (2 : Nat))
def advance (l : Layer) (j : Nat) (p : Word) := stop l j p + (w (capacity l j) <<< (2 : Nat))
def low (old value : Word) := replaceWord32 old 0 (value.truncate 32)
def high (old value : Word) := replaceWord32 old 1 (value.truncate 32)

def common (l : Layer) (j : Nat) (p off old : Word) : Word :=
  if off = 24#64 then 0
  else if off = 16#64 then high old (((w j >>> (1 : Nat)) <<< (6 : Nat)) + 0x92000)
  else if off = 56#64 then low old (stop l j p)
  else if off = 48#64 then high (low old (output l j p)) (output l j p)
  else if off = 8#64 then high (low old (limit l j p)) (w (modulus l j))
  else if off = 0#64 then high (low old p) p
  else old

theorem addr_nat (hj : j ≤ 1984) : (addr j).toNat = base j := by
  exact bv_ofNat_toNat_of_lt (by unfold base; omega)

theorem valid (hj : j < 1984) {a : Word} (ha : a = addr j)
    (off : Word) (k : Nat) (ho : off.toNat + k ≤ 64) (hk : k = 4 ∨ k = 8)
    (al : off.toNat % k = 0) : accessValid (a + off) k = true := by
  simp only [accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
    ha,BitVec.toNat_add,addr_nat (Nat.le_of_lt hj),base]
  rcases hk with rfl | rfl <;> omega

theorem aligned (hj : j < 1984) {a : Word} (ha : a = addr j) : a.toNat % 8 = 0 := by
  rw [ha,addr_nat (Nat.le_of_lt hj),base]
  omega

abbrev install.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x18) (.c 5#64))
  let e1 : E := (.bin .add (.reg .x9) e0)
  let e2 : E := (.bin .add e1 e0)
  let e3 : E := (.bin .sll (.reg .x18) (.c 2#64))
  let e4 : E := (.bin .add e2 e3)
  let e5 : E := (.bin .srl (.reg .x8) (.c 1#64))
  let e6 : E := (.bin .sll e5 (.c 6#64))
  let e7 : E := (.bin .add e6 (.c 0x92000#64))
  ⟨⟨{ RegFile.init with r9 := (.bin .add e4 e3), r19 := e7, r20 := (.c 0x92000#64) }, [(⟨(some (.reg .x4)), 24#64⟩, (.c 0#64)), (⟨(some (.reg .x4)), 16#64⟩, (.bin (.st .w 4) (.ld (.bin .add (.reg .x4) (.c 16#64))) e7)), (⟨(some (.reg .x4)), 56#64⟩, (.bin (.st .w 0) (.ld (.bin .add (.reg .x4) (.c 56#64))) e4)), (⟨(some (.reg .x4)), 48#64⟩, (.bin (.st .w 4) (.bin (.st .w 0) (.ld (.bin .add (.reg .x4) (.c 48#64))) e2) e2)), (⟨(some (.reg .x4)), 8#64⟩, (.bin (.st .w 4) (.bin (.st .w 0) (.ld (.bin .add (.reg .x4) (.c 8#64))) e1) (.reg .x17))), (⟨(some (.reg .x4)), 0#64⟩, (.bin (.st .w 4) (.bin (.st .w 0) (.ld (.reg .x4)) (.reg .x9)) (.reg .x9)))], [.valid ⟨(some (.reg .x4)), 24#64⟩ 8, .valid ⟨(some (.reg .x4)), 20#64⟩ 4, .valid ⟨(some (.reg .x4)), 56#64⟩ 4, .valid ⟨(some (.reg .x4)), 52#64⟩ 4, .valid ⟨(some (.reg .x4)), 48#64⟩ 4, .valid ⟨(some (.reg .x4)), 12#64⟩ 4, .valid ⟨(some (.reg .x4)), 8#64⟩ 4, .valid ⟨(some (.reg .x4)), 4#64⟩ 4, .align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 0#64⟩ 4]⟩, (.ite .eq (.reg .x17) (.c 0#64) (.c 0x38f4#64) (.c 0x38cc#64)), .branch, 20, 20⟩
theorem install : (symRun {} (part .ht0 63 20) (pc .ht0 63) 20) = some install.res := by rfl

def put (l : Layer) : Result :=
  { install.res with
    pc := .ite .eq (.reg .x17) (.c 0)
      (.c (pc l (atTip l))) (.c (pc l (atRow l+20))) }

private theorem put_exec (l : Layer) :
    symRun {} (part l (atRow l) 20) (pc l (atRow l)) 20 = some (put l) := by
  cases l <;> rfl

theorem put_mem (a : s.getReg .x4 = addr j) (ix : s.getReg .x8 = w j)
    (ptr : s.getReg .x9 = p) (m : s.getReg .x17 = w (modulus l j))
    (cap : s.getReg .x18 = w (capacity l j)) (off : Word) :
    ((put l).toState s).getMem (addr j + off) =
      common l j p off (s.getMem (addr j + off)) := by
  simp only [Result.toState_getMem,put,install.res,memEval_cons,memEval_nil,Addr.eval,E.eval,
    BinOp.eval,a,ix,ptr,m,cap,BitVec.add_right_inj]
  unfold common
  split_ifs <;> first | rfl | (subst off; rfl) | (subst off; rw [BitVec.add_zero]; rfl)

theorem put_steps (hp : s.pc = pc l (atRow l)) (hj : j < count l) (a : s.getReg .x4 = addr j)
    (m : s.getReg .x17 = w (modulus l j)) :
    Steps image s 20 20 ((put l).toState s) ∧
    ((put l).toState s).pc = if j < count l / 2 then pc l (atRow l+20) else pc l (atTip l) := by
  have h := hj.trans_le (count_le l)
  have ok : (put l).obligs s := by
    simp only [Result.obligs,put,install.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,aligned h a,?_⟩
    all_goals exact valid h a _ _ (by decide) (by decide) (by decide)
  refine ⟨symRun_sound (put_exec l) (here l _ _ (by cases l <;> decide)) s hp ok,?_⟩
  change (if (s.getReg .x17 == 0) then pc l (atTip l) else pc l (atRow l+20)) = _
  simp only [m,beq_iff_eq,tip_test]
  split_ifs <;> first | rfl | omega

def cut (l : Layer) : Nat := choose l 512 1024 512
def bias (l : Layer) : Word := choose l 0 (-32#64) 0
def leaf (l : Layer) (j : Nat) (first : Word) :=
  if j < cut l then w j + bias l else w j - first

def header (l : Layer) (j : Nat) (first level : Word) : Word :=
  if j < count l / 2 then
    ((w j - first) <<< (16 : Nat)) ||| (level <<< (28 : Nat)) ||| choose l 0x200 0x1200 0x2200
  else (leaf l j first <<< (16 : Nat)) ||| choose l 0x100 0x1100 0x2100

def links (l : Layer) (j : Nat) (first off old : Word) : Word :=
  if j < count l / 2 then
    if off = 16#64 then low old ((w j <<< (7 : Nat)) + 0x92000) else old
  else if off = 40#64 then low old (72 * leaf l j first + 0x80000)
  else if off = 16#64 then low old 0 else old

abbrev tip0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r19 := (.bin .sub (.reg .x8) (.reg .x13)), r20 := (.c 0x200#64) }, [(⟨(some (.reg .x4)), 16#64⟩, (.bin (.st .w 0) (.ld (.bin .add (.reg .x4) (.c 16#64))) (.c 0#64)))], [.align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 16#64⟩ 4]⟩, (.ite .geu (.reg .x8) (.c 0x200#64) (.c 0x3908#64) (.c 0x3904#64)), .branch, 4, 4⟩
theorem tip0 : (symRun {} (part .ht0 93 4) (pc .ht0 93) 4) = some tip0.res := by rfl
abbrev tip1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r19 := (.bin .sub (.reg .x8) (.reg .x13)), r20 := (.c 0x400#64) }, [(⟨(some (.reg .x4)), 16#64⟩, (.bin (.st .w 0) (.ld (.bin .add (.reg .x4) (.c 16#64))) (.c 0#64)))], [.align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 16#64⟩ 4]⟩, (.ite .geu (.reg .x8) (.c 0x400#64) (.c 0x43d8#64) (.c 0x43d4#64)), .branch, 4, 4⟩
theorem tip1 : (symRun {} (part .ht1 104 4) (pc .ht1 104) 4) = some tip1.res := by rfl
abbrev tip2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r19 := (.bin .sub (.reg .x8) (.reg .x13)), r20 := (.c 0x200#64) }, [(⟨(some (.reg .x4)), 16#64⟩, (.bin (.st .w 0) (.ld (.bin .add (.reg .x4) (.c 16#64))) (.c 0#64)))], [.align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 16#64⟩ 4]⟩, (.ite .geu (.reg .x8) (.c 0x200#64) (.c 0x4edc#64) (.c 0x4ed8#64)), .branch, 4, 4⟩
theorem tip2 : (symRun {} (part .ht2 94 4) (pc .ht2 94) 4) = some tip2.res := by rfl
abbrev short0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r19 := (.reg .x8) }, [], []⟩, (.c 0x3908#64), .fuel, 1, 1⟩
theorem short0 : (symRun {} (part .ht0 97 1) (pc .ht0 97) 1) = some short0.res := by rfl
abbrev short1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r19 := (.bin .add (.reg .x8) (.c 0xffffffffffffffe0#64)) }, [], []⟩, (.c 0x43d8#64), .fuel, 1, 1⟩
theorem short1 : (symRun {} (part .ht1 108 1) (pc .ht1 108) 1) = some short1.res := by rfl
abbrev short2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r19 := (.reg .x8) }, [], []⟩, (.c 0x4edc#64), .fuel, 1, 1⟩
theorem short2 : (symRun {} (part .ht2 98 1) (pc .ht2 98) 1) = some short2.res := by rfl

def tip (l : Layer) := choose l tip0.res tip1.res tip2.res
def short (l : Layer) := choose l short0.res short1.res short2.res

private theorem tip_exec (l : Layer) :
    symRun {} (part l (atTip l) 4) (pc l (atTip l)) 4 = some (tip l) := by
  cases l
  · exact tip2
  · exact tip1
  · exact tip0

private theorem short_exec (l : Layer) :
    symRun {} (part l (atTip l+4) 1) (pc l (atTip l+4)) 1 = some (short l) := by
  cases l
  · exact short2
  · exact short1
  · exact short0

theorem tip_position (hp : s.pc = pc l (atTip l)) (hj : j < 1984) (a : s.getReg .x4 = addr j)
    (ix : s.getReg .x8 = w j) (head : s.getReg .x13 = first) :
    ∃ t k, Steps image s k k t ∧ k ≤ 5 ∧ t.pc = pc l (atTip l+5) ∧
      t.getReg .x19 = leaf l j first ∧ RegsPreserved [.x19,.x20] s t ∧
      ∀ off : Word, t.getMem (addr j + off) =
        if off = 16#64 then low (s.getMem (addr j + off)) 0 else s.getMem (addr j + off) := by
  let u := (tip l).toState s
  have ok : (tip l).obligs s := by
    cases l <;> exact ⟨aligned hj a,valid hj a 16 4 (by decide) (by decide) (by decide)⟩
  have run : Steps image s 4 4 u := by
    have h := symRun_sound (tip_exec l) (here l _ _ (by cases l <;> decide)) s hp ok
    cases l <;> exact h
  have next : u.pc = if j < cut l then pc l (atTip l+4) else pc l (atTip l+5) := by
    have eq : u.pc = if !(s.getReg .x8).ult (w (cut l)) then pc l (atTip l+5) else pc l (atTip l+4) := by
      cases l <;> rfl
    have bound : cut l < 2^64 := by cases l <;> decide
    rw [eq,ix,BitVec.ult,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt bound]
    by_cases small : j < cut l <;> simp [small]
  have mem (off : Word) : u.getMem (addr j + off) =
      if off = 16#64 then low (s.getMem (addr j + off)) 0 else s.getMem (addr j + off) := by
    have same : u.mem = (tip0.res.toState s).mem := by cases l <;> rfl
    rw [MachineState.getMem,same]
    change (tip0.res.toState s).getMem _ = _
    simp only [Result.toState_getMem,tip0.res,memEval_cons,memEval_nil,Addr.eval,E.eval,
      BinOp.eval,a,BitVec.add_right_inj]
    split_ifs <;> first | rfl | (subst off; rfl)
  by_cases small : j < cut l
  · rw [if_pos small] at next
    have last : Steps image u 1 1 ((short l).toState u) := by
      have ok : (short l).obligs u := by cases l <;> trivial
      have h := symRun_sound (short_exec l) (here l _ _ (by cases l <;> decide)) u next ok
      cases l <;> exact h
    refine ⟨_,_,run.trans last,by decide,by cases l <;> rfl,?_,?_,?_⟩
    · rw [leaf,if_pos small,← ix]
      cases l <;> first | rfl | exact (BitVec.add_zero (s.getReg .x8)).symm
    · intro r hr
      cases l <;> cases r <;> first | exact absurd hr (by decide) | rfl
    · intro off
      exact (show ((short l).toState u).getMem (addr j + off) = u.getMem (addr j + off)
        by cases l <;> rfl).trans (mem off)
  · rw [if_neg small] at next
    refine ⟨_,_,run,by decide,next,?_,?_,mem⟩
    · rw [leaf,if_neg small,← ix,← head]
      cases l <;> rfl
    · cases l <;> exact SymState.regsPreserved (st := _) (by rfl) s _

#print axioms put_steps
#print axioms tip_position
end Alias29.U2752.LowerFrames
