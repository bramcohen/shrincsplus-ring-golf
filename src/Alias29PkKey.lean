import Alias29PkMerge
/- Adapted from 2756 Match/Machine/PkMath, PkWords, PkCalls and S2795/Machine helpers. -/
namespace Alias29.Images.Pk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup
set_option maxRecDepth 6400
set_option linter.unusedSimpArgs false
/- Entry and return blocks adapted from Match/Machine/KeygenTopOk. -/
def CODE_kg_start := unpack 32 34 Sections.CODE_kg_start
def CODE_kg_root := unpack 32 84 Sections.CODE_kg_root
def NodeAt (s : MachineState) (a : Word) (x : Node) :=
  s.getMem a = nodeLo0 x ∧ s.getMem (a+8#64) = nodeLo1 x ∧ s.getMem (a+16#64) = 0#64
theorem read_pk (t : MachineState) (pk : PublicKey) (h0 : t.getMem 32#64 = pk.extractLsb' 0 64) (h1 : t.getMem 40#64 = pk.extractLsb' 64 64) :
    readBuffer t 32 16 = pk := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD t 32 16 i hi]
  have hb := getByte_aligned_eq t 32#64 (by decide) (i / 64) (i % 64 / 8) (by omega) (by simp; omega)
  rw [show (32#64 : Word).toNat + (8 * (i / 64) + i % 64 / 8) = 32 + i / 8 by simp; omega] at hb
  rw [hb, extractByte_getLsbD, show i % 64 / 8 * 8 + i % 8 = i % 64 by omega]
  have hw : t.getMem (32#64 + BitVec.ofNat 64 (8 * (i / 64))) = pk.extractLsb' (64 * (i / 64)) 64 := by
    rcases (show i / 64 = 0 ∨ i / 64 = 1 by omega) with h | h <;> rw [h]
    exacts [h0, h1]
  rw [hw, BitVec.getLsbD_extractLsb']
  simp only [show i % 8 < 8 by omega, show i % 64 < 64 by omega, decide_true, Bool.true_and, Nat.zero_add,
    show 64 * (i / 64) + i % 64 = i by omega]

abbrev PK (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)
theorem blk {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg ((CODE_kg_start.drop k).take len) (PK k) fuel = some r) (h : k + len ≤ 34)
    (s : MachineState) (hpc : s.pc = PK k) (ho : r.obligs s) : Steps Keygen.image s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub Sections.keygen_CODE_kg_start_at k len h) s hpc ho
abbrev k0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x1020#64), r10 := (.c 3#64), r11 := (.c 0#64), r12 := (.c 0x50000#64), r13 := (.c 0xffffffffffffffff#64), r14 := (.c 0xffffffffffffffff#64), r15 := (.reg .x2), r16 := (.bin .add (.reg .x2) (.c 128#64)) }, [], []⟩, (.c 0x209c#64), .jump, 8, 8⟩
theorem k0 : (symRun {} ((CODE_kg_start.drop 0).take 8) (PK 0) 40) = some k0.res := by rfl
abbrev k8.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 0x50000#64) }, [], []⟩, (.ite .ne (.reg .x10) (.c 0#64) (.c 0x1040#64) (.c 0x1028#64)), .branch, 2, 2⟩
theorem k8 : (symRun {} ((CODE_kg_start.drop 8).take 2) (PK 8) 40) = some k8.res := by rfl
abbrev k10.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [(⟨(some (.reg .x5)), 112#64⟩, (.c 0#64)), (⟨(some (.reg .x5)), 104#64⟩, (.c 0#64)), (⟨(some (.reg .x5)), 96#64⟩, (.c 0#64)), (⟨(some (.reg .x5)), 80#64⟩, (.c 0#64)), (⟨(some (.reg .x5)), 72#64⟩, (.c 0#64)), (⟨(some (.reg .x5)), 64#64⟩, (.c 0#64))], [.valid ⟨(some (.reg .x5)), 112#64⟩ 8, .valid ⟨(some (.reg .x5)), 104#64⟩ 8, .valid ⟨(some (.reg .x5)), 96#64⟩ 8, .valid ⟨(some (.reg .x5)), 80#64⟩ 8, .valid ⟨(some (.reg .x5)), 72#64⟩ 8, .valid ⟨(some (.reg .x5)), 64#64⟩ 8]⟩, (.c 0x1040#64), .endOfCode, 6, 6⟩
theorem k10 : (symRun ⟨true⟩ ((CODE_kg_start.drop 10).take 6) (PK 10) 40) = some k10.res := by rfl
abbrev k16.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x106c#64), r10 := (.c 0x80003200#64), r11 := (.c 0#64), r12 := (.ld (.bin .add (.reg .x5) (.c 64#64))), r13 := (.ld (.bin .add (.reg .x5) (.c 72#64))), r14 := (.ld (.bin .add (.reg .x5) (.c 80#64))), r15 := (.ld (.bin .add (.reg .x5) (.c 96#64))), r16 := (.ld (.bin .add (.reg .x5) (.c 104#64))), r17 := (.ld (.bin .add (.reg .x5) (.c 112#64))) }, [], [.valid ⟨(some (.reg .x5)), 112#64⟩ 8, .valid ⟨(some (.reg .x5)), 104#64⟩ 8, .valid ⟨(some (.reg .x5)), 96#64⟩ 8, .valid ⟨(some (.reg .x5)), 80#64⟩ 8, .valid ⟨(some (.reg .x5)), 72#64⟩ 8, .valid ⟨(some (.reg .x5)), 64#64⟩ 8]⟩, (.c 0x1b18#64), .jump, 11, 11⟩
theorem k16 : (symRun {} ((CODE_kg_start.drop 16).take 11) (PK 16) 40) = some k16.res := by rfl
abbrev k27.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.c 0x23e4#64), .jump, 1, 1⟩
theorem k27 : (symRun {} ((CODE_kg_start.drop 27).take 1) (PK 27) 40) = some k27.res := by rfl
abbrev k28.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 1#64), r10 := (.c 0#64) }, [(⟨none, 40#64⟩, (.ld (.bin .add (.reg .x12) (.c 8#64)))), (⟨none, 32#64⟩, (.reg .x5))], [.ne ⟨(some (.reg .x12)), 8#64⟩ ⟨none, 32#64⟩, .valid ⟨(some (.reg .x12)), 8#64⟩ 8]⟩, (.c 0x1084#64), .endOfCode, 5, 5⟩
theorem k28 : (symRun ⟨true⟩ ((CODE_kg_start.drop 28).take 5) (PK 28) 40) = some k28.res := by rfl

abbrev k82.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.ld (.reg .x12)) }, [], [.valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x1070#64), .jump, 2, 2⟩
theorem k82 : (symRun ⟨true⟩ ((CODE_kg_root.drop 82).take 2) (Pk.pc Keygen.PC_CODE_kg_root 82) 40) = some k82.res := by rfl

theorem finish (s : MachineState) (pk : PublicKey) (hp : s.pc = Pk.pc Keygen.PC_CODE_kg_root 82)
    (h12 : s.getReg .x12 = ADDR_HOUT) (hk : PackedAt s pk) :
    ∃ t, Steps Keygen.image s 7 7 t ∧ fetch Keygen.image t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk := by
  have su := symRun_sound k82 (CodeAt.sub Sections.keygen_CODE_kg_root_at 82 2 (by decide)) s hp (by
    simp only [Result.obligs,k82.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h12]; decide)
  have u12 : (k82.res.toState s).getReg .x12 = ADDR_HOUT := h12
  have u5 : (k82.res.toState s).getReg .x5 = pk.extractLsb' 0 64 := by
    simp only [Result.toState_getReg,k82.res,RegFile.get,E.eval,h12]
    exact hk.1
  have u8 : (k82.res.toState s).getMem 0x1048#64 = pk.extractLsb' 64 64 := hk.2
  have up : (k82.res.toState s).pc = PK 28 := rfl
  generalize k82.res.toState s = u at *
  have ut := blk k28 (by decide) u up (by
    simp only [Result.obligs,k28.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,u12]; decide)
  refine ⟨_,su.trans ut,(CodeAt.fetch_at Sections.keygen_CODE_kg_start_at 33 0x00000073#32 rfl _ rfl).trans decode_ecall,
    rfl,rfl,read_pk _ _ ?_ ?_⟩ <;>
    simp [Result.toState,k28.res,SymState.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,u12,u5,ADDR_HOUT,u8]

/-- The two children of the root, or zeros after a failed search. -/
theorem top_run (t : MachineState) (hpc : t.pc = PK 8) (top : Option (Node × Node))
    (h : match top with | none => t.getReg .x10 = 0#64 | some p => t.getReg .x10 = 1#64 ∧ NodeAt t 0x50040#64 p.1 ∧ NodeAt t 0x50060#64 p.2) :
    ∃ u n, n ≤ 8 ∧ Steps Keygen.image t n n u ∧ u.pc = PK 16 ∧ u.getReg .x5 = 0x50000#64 ∧ NodeAt u 0x50040#64 ((top).getD (0, 0)).1 ∧
      NodeAt u 0x50060#64 ((top).getD (0, 0)).2 := by
  have s1 := blk k8 (by decide) t hpc trivial
  cases top with
  | none =>
    have p1 : (k8.res.toState t).pc = PK 10 := by
      change (if (t.getReg .x10 != 0#64) = true then _ else _) = _
      rw [h]; rfl
    have x1 : (k8.res.toState t).getReg .x5 = 0x50000#64 := rfl
    have s2 := blk k10 (by decide) (k8.res.toState t) p1 (by
      simp only [Result.obligs, k10.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x1]; decide)
    refine ⟨_, 8, le_rfl, s1.trans s2, rfl, x1, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp only [Result.toState, SymState.toState_getMem, k10.res, memEval, Addr.eval, E.eval, x1] <;> rfl
  | some p =>
    have p1 : (k8.res.toState t).pc = PK 16 := by
      change (if (t.getReg .x10 != 0#64) = true then _ else _) = _
      rw [h.1]; rfl

    exact ⟨_,2,by decide,s1,p1,rfl,h.2⟩

def KgResult (t : MachineState) : Option (Node × Node) → Prop
  | none => t.getReg .x10 = 0#64
  | some p => t.getReg .x10 = 1#64 ∧ NodeAt t 0x50040#64 p.1 ∧ NodeAt t 0x50060#64 p.2

theorem load_run (t : MachineState) (hpc : t.pc = PK 8) (top : Option (Node × Node)) (h : KgResult t top) :
    ∃ v n, n ≤ 19 ∧ Steps Keygen.image t n n v ∧ v.pc = Keygen.PC_CODE_hash_merge_m ∧
        v.getReg .x1 = PK 27 ∧ request v (top.getD (0,0)) := by
  obtain ⟨t',n,hn,st,p',x5,n0,n1⟩ := top_run t hpc top (by cases top <;> exact h)
  have hs' := blk k16 (by decide) t' p' (by
    simp only [Result.obligs, k16.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x5]; decide)
  have rd : ∀ o : Word, t'.getMem (t'.getReg .x5 + o) = t'.getMem (0x50000#64 + o) := fun o => by rw [x5]
  set v := k16.res.toState t'

  exact ⟨v,n+11,by omega,st.trans hs',rfl,rfl,rfl,rfl,(rd _).trans n0.1,(rd _).trans n0.2.1,
      (rd _).trans n0.2.2,(rd _).trans n1.1,(rd _).trans n1.2.1,(rd _).trans n1.2.2⟩
#print axioms finish
#print axioms load_run

end Alias29.Images.Pk
