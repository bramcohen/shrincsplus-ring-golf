import Alias29PkMath
import Alias29DpMath
/- Adapted from 2756 Match/Machine/PkMath, PkWords, PkCalls and S2795/Machine helpers. -/
namespace Alias29.Images.Pk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup
set_option maxRecDepth 6400
set_option linter.unusedSimpArgs false
open Dp
abbrev ADDR_HOUT : BitVec 64 := 0x1040#64
def hashBufRange : List (Nat × Nat) := [(0x1000, 0x1060)]
def CODE_pk_chain := window Sections.CODE_kg_root 0 82
theorem kgAt : CodeAt Keygen.image Keygen.PC_CODE_kg_root CODE_pk_chain :=
  CodeAt_sub Sections.keygen_CODE_kg_root_at 0 82 (by decide)
theorem vfAt : CodeAt Verify.image Verify.PC_CODE_vf_packed CODE_pk_chain := by
  have e : slice Sections.CODE_kg_root 0 82 = slice Sections.CODE_vf_packed 0 82 := by decide +kernel
  unfold CODE_pk_chain
  rw [window_eq,e,←window_eq]
  exact CodeAt_sub Sections.verify_CODE_vf_packed_at 0 82 (by decide)

theorem memEval_eq_of_ne (s : MachineState) (ws : SymMem) (a : Word)
    (h : ∀ kv ∈ ws, a ≠ kv.1.eval s) : memEval s ws a = s.getMem a := by
  induction ws with
  | nil => rfl
  | cons kv ws ih =>
    simp only [memEval]
    rw [if_neg (h kv (by simp))]
    exact ih (fun kv' hkv' => h kv' (by simp [hkv']))

theorem SymState.memEqOutside {ranges : List (Nat × Nat)} {st : SymState}
    (s : MachineState) (pc : Word)
    (h : ∀ kv ∈ st.mem, ∀ a : Word,
      (∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → a ≠ kv.1.eval s) :
    MemEqOutside ranges s (st.toState s pc) := fun a ha => by
  rw [SymState.toState_getMem]
  exact memEval_eq_of_ne s st.mem a (fun kv hkv => h kv hkv a ha)

def allClob : List Reg := callerClob ++ [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]
def HoutAt (s : MachineState) (ans : BitVec 256) : Prop := ∀ i < 4, s.getMem (ADDR_HOUT + BitVec.ofNat 64 (8 * i)) = ans.extractLsb' (64 * i) 64
def PackedAt (t : MachineState) (pk : PublicKey) : Prop :=
  t.getMem 0x1040#64 = pk.extractLsb' 0 64 ∧ t.getMem 0x1048#64 = pk.extractLsb' 64 64

set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

abbrev pc (base : Word) (i : Nat) := base + BitVec.ofNat 64 (4*i)
def part (i n : Nat) := (CODE_pk_chain.drop i).take n

variable {im : Image} {base : Word}

theorem straight {r : Result} {i n : Nat}
    (hc : CodeAt im base CODE_pk_chain)
    (hr : symRun ⟨true⟩ (part i n) 0x1000#64 60 = some r)
    (hi : allPcIndep (part i n) = true) (hle : i+n ≤ 82)
    (s : MachineState) (hp : s.pc = pc base i) (ho : r.obligs s)
    (he : r.pc.eval s = 0x1000#64 + BitVec.ofNat 64 (4*n)) :
    Steps im s r.steps r.cycles (r.st.toState s (pc base (i+n))) := by
  have h := symRun_reloc hr hi (CodeAt.sub hc i n hle) s hp ho
  rw [he, bv_reloc_pc0] at h
  unfold pc at *
  rw [BitVec.add_assoc, bv_ofNat_add, ← Nat.mul_add] at h
  exact h

theorem outside {st : SymState} (s : MachineState) (p : Word)
    (h : ∀ kv ∈ st.mem, 4096 ≤ (kv.1.eval s).toNat ∧ (kv.1.eval s).toNat < 4192) :
    MemEqOutside hashBufRange s (st.toState s p) := by
  refine SymState.memEqOutside s p fun kv hm a ha e => ?_
  have h1 := ha (4096,4192) (by simp [hashBufRange])
  have h2 := h kv hm
  rw [e] at h1
  omega

abbrev p47.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 8#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .add (.reg .x12) (.c 24#64))
  let e3 : E := (.ld e2)
  let e4 : E := (.bin .add e1 e3)
  let e5 : E := (.ld (.reg .x12))
  let e6 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e7 : E := (.ld e6)
  let e8 : E := (.bin .add e5 e7)
  let e9 : E := (.bin .sltu e8 e7)
  let e10 : E := (.bin .add e4 e9)
  let e11 : E := (.bin .sltu e10 e9)
  ⟨⟨{ RegFile.init with r6 := e11, r13 := e8, r14 := e10, r15 := (.bin .add (.bin .sltu e4 e3) e11), r16 := e7, r17 := e3 }, [], [.valid ⟨(some (.reg .x12)), 24#64⟩ 8, .valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x102c#64), .endOfCode, 11, 11⟩
theorem p47 : (symRun ⟨true⟩ (part 47 11) 0x1000#64 60) = some p47.res := by rfl
abbrev p58.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .mul (.reg .x14) (.reg .x21))
  let e1 : E := (.bin .mulhu (.reg .x13) (.reg .x21))
  let e2 : E := (.bin .add e0 e1)
  let e3 : E := (.bin .sltu e2 e1)
  let e4 : E := (.bin .mulhu (.reg .x14) (.reg .x21))
  ⟨⟨{ RegFile.init with r6 := e3, r7 := e4, r13 := (.bin .mul (.reg .x13) (.reg .x21)), r14 := e2, r15 := (.bin .add (.bin .add (.bin .mul (.reg .x15) (.reg .x21)) e4) e3) }, [], []⟩, (.c 0x1024#64), .endOfCode, 9, 24⟩
theorem p58 : (symRun ⟨true⟩ (part 58 9) 0x1000#64 60) = some p58.res := by rfl
abbrev p67.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x13) (.reg .x15))
  let e1 : E := (.bin .sltu e0 (.reg .x15))
  let e2 : E := (.bin .add (.reg .x14) e1)
  let e3 : E := (.bin .sltu e2 e1)
  ⟨⟨{ RegFile.init with r6 := e3, r13 := (.bin .add e0 e3), r14 := e2 }, [], []⟩, (.c 0x1014#64), .endOfCode, 5, 5⟩
theorem p67 : (symRun ⟨true⟩ (part 67 5) 0x1000#64 60) = some p67.res := by rfl
abbrev p72.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .and (.reg .x13) (.reg .x14))
  let e1 : E := (.bin .add e0 (.c 1#64))
  ⟨⟨{ RegFile.init with r6 := e1 }, [], []⟩, (.ite .ne e1 (.c 0#64) (.c 0x1014#64) (.c 0x100c#64)), .branch, 3, 3⟩
theorem p72 : (symRun ⟨true⟩ (part 72 3) 0x1000#64 60) = some p72.res := by rfl
abbrev p75.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r13 := (.c 0#64), r14 := (.c 0#64) }, [], []⟩, (.c 0x1008#64), .endOfCode, 2, 2⟩
theorem p75 : (symRun ⟨true⟩ (part 75 2) 0x1000#64 60) = some p75.res := by rfl
abbrev p77.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x13) (.reg .x20))
  let e1 : E := (.bin .sltu e0 (.reg .x20))
  let e2 : E := (.bin .add (.reg .x14) e1)
  ⟨⟨{ RegFile.init with r6 := e1, r13 := e0, r14 := e2 }, [(⟨(some (.reg .x12)), 8#64⟩, e2), (⟨(some (.reg .x12)), 0#64⟩, e0)], [.valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x1014#64), .endOfCode, 5, 5⟩
theorem p77 : (symRun ⟨true⟩ (part 77 5) 0x1000#64 60) = some p77.res := by rfl

abbrev regs : List Reg := [.x6,.x7,.x13,.x14,.x15,.x16,.x17]
abbrev triple (s : MachineState) : Nat :=
  (s.getReg .x13).toNat + 2^64*(s.getReg .x14).toNat + 2^128*(s.getReg .x15).toNat
abbrev pair (s : MachineState) : Nat := (s.getReg .x13).toNat + 2^64*(s.getReg .x14).toNat

theorem fold_run (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (z : BitVec 256)
    (hp : s.pc = pc base 47) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h21 : s.getReg .x21 = 5#64) (ho : HoutAt s z) :
    ∃ t n, n ≤ 30 ∧ Steps im s n (n+15) t ∧ t.pc = pc base 77 ∧ pair t = rootFold z.toNat ∧
      RegsPreserved regs s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have idr : ∀ r ∈ regs, r ∈ regs := fun _ h => h
  have st := straight hc p47 rfl (by decide) s hp (by
    simp only [Result.obligs, p47.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12]; decide) rfl
  let u := p47.res.st.toState s (pc base 58)
  have ru : RegsPreserved regs s u := SymState.regsPreserved rfl s _
  have mu : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have su : Steps im s 11 11 u := st
  have pu : u.pc = pc base 58 := rfl
  have hu : triple u = z.toNat % 2^128 + z.toNat / 2^128 := by
    have e0 : s.getMem ADDR_HOUT = z.extractLsb' 0 64 := ho 0 (by decide)
    have e1 : s.getMem (ADDR_HOUT + 8#64) = z.extractLsb' 64 64 := ho 1 (by decide)
    have e2 : s.getMem (ADDR_HOUT + 16#64) = z.extractLsb' 128 64 := ho 2 (by decide)
    have e3 : s.getMem (ADDR_HOUT + 24#64) = z.extractLsb' 192 64 := ho 3 (by decide)
    simp only [triple, u, SymState.toState_getReg, p47.res, RegFile.get, E.eval, BinOp.eval,
      h12, BitVec.add_zero, e0,e1,e2,e3]
    exact sum_halves z
  clear_value u
  have uv := straight hc p58 rfl (by decide) u pu trivial rfl
  let v := p58.res.st.toState u (pc base 67)
  have rv : RegsPreserved regs s v := ru.trans (SymState.regsPreserved (clob := regs) rfl u _) idr idr
  have mv : ∀ a, v.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (mu a)
  have sv : Steps im s 20 35 v := su.trans uv
  have pv : v.pc = pc base 67 := rfl
  have hn := z.isLt
  have hv : triple v = 5 * (z.toNat % 2^128 + z.toNat / 2^128) := by
    have u21 := (ru .x21 (by decide)).trans h21
    simp only [triple, v, SymState.toState_getReg, p58.res, RegFile.get, E.eval, BinOp.eval, u21]
    exact mul_halves _ _ _ _ hu (by omega)
  clear_value v
  have vw := straight hc p67 rfl (by decide) v pv trivial rfl
  let w := p67.res.st.toState v (pc base 72)
  have rw' : RegsPreserved regs s w := rv.trans (SymState.regsPreserved (clob := regs) rfl v _) idr idr
  have mw : ∀ a, w.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (mv a)
  have sw : Steps im s 25 40 w := sv.trans vw
  have pw : w.pc = pc base 72 := rfl
  have hw := canonical (w.getReg .x13) (w.getReg .x14) z (by
    simp only [w, SymState.toState_getReg, p67.res, RegFile.get, E.eval, BinOp.eval]
    exact end_carry _ _ _ _ hv (by omega))
  clear_value w
  have wx := symRun_reloc p72 (by rfl) (CodeAt.sub hc 72 3 (by decide)) w pw trivial
  generalize hx : p72.res.st.toState w _ = x at wx
  have rx : RegsPreserved regs s x := by rw [← hx]; exact rw'.trans (SymState.regsPreserved (clob := regs) rfl w _) idr idr
  have mx : ∀ a, x.getMem a = s.getMem a := by rw [← hx]; exact fun a => (SymState.memEq_of_nil rfl w _ a).trans (mw a)
  have px : x.pc = if (w.getReg .x13 &&& w.getReg .x14) + 1#64 = 0#64 then pc base 75 else pc base 77 := by
    rw [← hx]
    simp only [SymState.toState_pc, p72.res, E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne]
    split_ifs <;> first | exact bv_reloc_off base _ _ _ rfl | contradiction
  split_ifs at px hw with he
  · have xy := straight hc p75 rfl (by decide) x px trivial rfl
    exact ⟨_,30,le_rfl,(sw.trans wx).trans xy,rfl,hw.symm,
      rx.trans (SymState.regsPreserved (clob := regs) rfl x _) idr idr,
      fun a => (SymState.memEq_of_nil rfl x _ a).trans (mx a)⟩
  · exact ⟨x,28,by decide,sw.trans wx,px, by rw [← hx]; exact hw,rx,mx⟩

theorem pack_run (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 47) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2))
    (h21 : s.getReg .x21 = 5#64) (ho : HoutAt s z) :
    ∃ t n, n ≤ 35 ∧ Steps im s n (n+15) t ∧ t.pc = pc base 82 ∧ t.getReg .x12 = ADDR_HOUT ∧
      PackedAt t (pkRootOf p z) ∧ RegsPreserved allClob s t ∧ MemEqOutside hashBufRange s t := by
  obtain ⟨u,n,hn,su,pu,hu,ru,mu⟩ := fold_run hc s z hp h12 h21 ho
  have u12 := (ru .x12 (by decide)).trans h12
  have u20 := (ru .x20 (by decide)).trans h20
  have uv := straight hc p77 rfl (by decide) u pu (by
    simp only [Result.obligs, p77.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u12]; decide) rfl
  have h := pack_last p z _ _ hu
  refine ⟨_,n+5,by omega, Steps.of_eq (su.trans uv) rfl (by simp only [p77.res]),rfl,u12,?_,
    ru.trans (SymState.regsPreserved (clob := regs) rfl u _) (by decide) (by decide), ?_⟩
  · unfold PackedAt
    simp only [SymState.toState_getMem, p77.res, memEval, Addr.eval, E.eval, BinOp.eval,
      u12, u20, ADDR_HOUT, BitVec.reduceAdd, BitVec.reduceEq, if_true, if_false]
    exact h
  · intro a ha
    have hv := outside (st := p77.res.st) u (pc base 82) (by
      simp only [p77.res, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, Addr.eval, E.eval, u12]; decide)
    exact (hv a ha).trans (mu a)

#print axioms pack_run

end Alias29.Images.Pk
