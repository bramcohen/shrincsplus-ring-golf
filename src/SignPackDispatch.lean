import SignPackProfile
import SymIrAbbrev2752
namespace Alias29.U2752.Signer.PackPrefix
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u : MachineState} {pc : Word} {n : Nat}

abbrev Update := Nat → Nat → (Word → Word) → (Word → Word) → Prop

def Effects (update : Update) :
    List Nat → (Word → Word) → (Word → Word) → Prop
  | [], m, m' => m' = m
  | r::rs, m, m' =>
    ∃ mid, update (144+rs.length) r m mid ∧ Effects update rs mid m'

structure Ready (s : MachineState) (n : Nat) : Prop where
  field : s.getReg .x3 = BitVec.ofNat 64 (0x70d68 + 24*n)
  offset : s.getReg .x4 = BitVec.ofNat 64 (17288 + 104*n)
  temp : s.getReg .x5 = 0x72000
  width : s.getReg .x6 = 104
  limit : s.getReg .x8 = 0x720d0

def Digit (update : Update) : Prop :=
  ∀ (s : MachineState) (n r : Nat), s.pc = 0x68e4 → n < 36 → 0 < r ∧ r ≤ 8585216 →
    Ready s (n+1) → s.getReg .x7 = BitVec.ofNat 64 r → (s.getReg .x31).toNat % 2 = 0 →
    ∃ t d c, Steps program s d c t ∧ d ≤ c ∧ c ≤ 432 ∧ t.getReg .x1 = s.getReg .x1 ∧
      (t.pc = 0x68dc ∨ (t.pc = s.getReg .x31 ∧ Ready t n ∧
        t.getReg .x7 = s.getReg .x7 ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x10 = s.getReg .x10 ∧ update (144+n) r s.getMem t.getMem))

def After (update : Update) (s t : MachineState) (rs : List Nat) : Prop :=
  t.getReg .x1 = s.getReg .x1 ∧
  (t.pc = 0x68dc ∨ (t.pc = 0x67fc ∧ Ready t 0 ∧ t.getReg .x2 = s.getReg .x2 ∧
    t.getReg .x10 = s.getReg .x10 ∧ Effects update rs s.getMem t.getMem))

def Run (update : Update) (s : MachineState) (rs : List Nat) (len : Nat) : Prop :=
  ∃ t d c, Steps program s d c t ∧ d ≤ c ∧ c ≤ len + 432*rs.length ∧ After update s t rs

variable {update : Update} {rs : List Nat} {len : Nat}

def Known (s : MachineState) (v : Option Word) :=
  ∀ w, v = some w → s.getReg .x7 = w

def load (s : MachineState) (pc x : Word) := (s.setReg .x7 x).setPC (pc+4)
def call (s : MachineState) (pc : Word) := (s.setReg .x31 (pc+4)).setPC 0x68e4

theorem Ready.load (h : Ready s n) (pc x : Word) : Ready (load s pc x) n :=
  ⟨h.field,h.offset,h.temp,h.width,h.limit⟩

theorem Ready.forCall (h : Ready s n) (pc : Word) : Ready (call s pc) n :=
  ⟨h.field,h.offset,h.temp,h.width,h.limit⟩

theorem prepend {x : Word} (step : Steps program s 1 1 (load s pc x))
    (run : Run update (load s pc x) rs len) : Run update s rs (len+1) := by
  obtain ⟨t,d,c,tail,dc,b,ret,out⟩ := run
  refine ⟨_,_,_,step.trans tail,by omega,by omega,ret,?_⟩
  rcases out with bad | ⟨p,rd,k,pr,m⟩
  · exact .inl bad
  · exact .inr ⟨p,rd,k,pr,m⟩

theorem Ready.digit {r : Nat} {ws : List (BitVec 32)} (h : Ready s (rs.length+1))
    (api : Digit update) (step : Steps program s 1 1 (call s pc))
    (bound : rs.length < 36) (radix : 0 < r ∧ r ≤ 8585216)
    (reg : s.getReg .x7 = BitVec.ofNat 64 r) (here : CodeAt program (pc+4) ws)
    (tail : ∀ u, u.pc = pc+4 → Ready u rs.length → u.getReg .x7 = BitVec.ofNat 64 r →
      Run update u rs ws.length) :
    Run update s (r::rs) (ws.length+1) := by
  have even : ((call s pc).getReg .x31).toNat % 2 = 0 := by
    change (pc+4).toNat % 2 = 0
    have := here.2.1
    omega
  obtain ⟨u,d,c,run,dc,b,ret,out⟩ := api (call s pc) _ _ rfl bound radix (h.forCall pc) reg even
  rcases out with bad | ⟨dest,ready,rad,keep,prof,mem⟩
  · exact ⟨_,_,_,step.trans run,by omega,by rw [List.length_cons]; omega,ret,.inl bad⟩
  obtain ⟨t,e,f,rest,ef,fb,tret,result⟩ := tail u dest ready (rad.trans reg)
  refine ⟨_,_,_,(step.trans run).trans rest,by omega,by rw [List.length_cons]; omega,
    tret.trans ret,?_⟩
  rcases result with bad | ⟨p,rd,k,pr,m⟩
  · exact .inl bad
  · exact .inr ⟨p,rd,k.trans keep,pr.trans prof,u.getMem,mem,m⟩

theorem execute (api : Digit update) {ws : List (BitVec 32)} {v : Option Word}
    (checked : check ws pc v rs = true) (here : CodeAt program pc ws) (p : s.pc = pc)
    (h : Ready s rs.length) (known : Known s v) (bound : rs.length ≤ 36) :
    Run update s rs ws.length := by
  induction ws generalizing pc v rs s with
  | nil => simp [check] at checked
  | cons w ws ih =>
    have fetch := here.fetch s p
    rw [check] at checked
    split at checked
    · rename_i imm decode
      have step : Steps program s 1 1 (load s pc (luiVal imm)) := by
        refine .step (fetch.trans decode) ?_ (.refl _)
        simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, load, p, luiVal]
      refine prepend step (ih checked here.tail rfl (h.load _ _) ?_ bound)
      intro a ha
      obtain rfl := Option.some.inj ha
      rfl
    · rename_i imm decode
      let x := s.getReg .x7 + signExtend12 imm
      have step : Steps program s 1 1 (load s pc x) := by
        refine .step (fetch.trans decode) ?_ (.refl _)
        simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, load, p, x]
      refine prepend step (ih checked here.tail rfl (h.load _ _) ?_ bound)
      intro a ha
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp ha
      rw [← known y hy]
      rfl
    · rename_i off decode
      cases rs with
      | nil => contradiction
      | cons r rs =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
        obtain ⟨⟨⟨target,reg⟩,range⟩,tail⟩ := checked
        have step : Steps program s 1 1 (call s pc) := by
          refine .step (fetch.trans decode) ?_ (.refl _)
          simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, call, p, target]
        subst v
        refine Ready.digit (rs := rs) h api step (by simpa using bound) range
          (known _ rfl) here.tail ?_
        intro u cp rd val
        refine ih tail here.tail cp rd ?_ (by simp at bound; omega)
        intro x e
        obtain rfl := Option.some.inj e
        exact val
    · rename_i off decode
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at checked
      obtain ⟨⟨target,rfl⟩,rfl⟩ := checked
      have step : Steps program s 1 1 (s.setPC 0x67fc) := by
        refine .step (fetch.trans decode) ?_ (.refl _)
        simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, p, target, MachineState.setReg]
      exact ⟨_,1,1,step,le_rfl,by simp,rfl,
        .inr ⟨rfl,⟨h.field,h.offset,h.temp,h.width,h.limit⟩,rfl,rfl,rfl⟩⟩
    · contradiction

theorem profile (api : Digit update) (k : Fin 4)
    (here : s.pc = entry k) (h : Ready s 36) : Run update s (radices k) (count k) := by
  have countEq : (script k).length = count k := length_words _ _ (bounds k).2.2.1
  rw [← countEq]
  exact execute api (verified k) (found k) here (by rw [length_radices]; exact h)
    (fun _ e => by contradiction) (by rw [length_radices])
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u : MachineState} {pc : Word} {n : Nat}

def loop : List (BitVec 32) := [0x0005b023, 0x00858593, 0xfec59ce3]

theorem sig_at : CodeAt program 0x6248 loop :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem acc_at : CodeAt program 0x6260 loop :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev zero.res : Result :=
  let e0 := (bA (eR .x11) (eC 8))
  ⟨⟨{ RegFile.init with r11 := e0 }, [((mA .x11 0), (eC 0))], [.valid (mA .x11 0) 8]⟩, (.ite .ne e0 (eR .x12) (eC 0x1000) (eC 0x100c)), .branch, 3, 3⟩
theorem zero : (symRun {} loop 4096 3) = some zero.res := by rfl

def cursor (s : MachineState) := s.getReg .x11
def limit (s : MachineState) := s.getReg .x12

structure Region (s : MachineState) (n : Nat) : Prop where
  aligned : (cursor s).toNat % 8 = 0
  distance : (cursor s).toNat + 8*n = (limit s).toNat
  bound : (limit s).toNat ≤ MEMORY_BYTES

def reset (s : MachineState) (t : MachineState) (a : Word) :=
  t.getMem a = if a.toNat % 8 = 0 ∧ (cursor s).toNat ≤ a.toNat ∧ a.toNat < (limit s).toNat
    then 0 else s.getMem a

structure Cleared (s t : MachineState) : Prop where
  regs : RegsPreserved [.x11] s t
  finish : cursor t = limit s
  mem : ∀ a, reset s t a

def next (s : MachineState) (pc : Word) := zero.res.st.toState s pc

theorem nextRegs (s : MachineState) (pc : Word) :
    RegsPreserved [.x11] s (next s pc) := SymState.regsPreserved rfl s _

theorem nextMem (s : MachineState) (pc a : Word) :
    (next s pc).getMem a = if a = cursor s then 0 else s.getMem a := by
  simp only [next, SymState.toState_getMem, zero.res, memEval_cons, memEval_nil,
    Addr.eval, E.eval, BitVec.add_zero]
  rfl

theorem Region.inc (h : Region s (n+1)) :
    (cursor s + 8).toNat = (cursor s).toNat + 8 := by
  obtain ⟨_,d,b⟩ := h
  have small : MEMORY_BYTES < 2^64 := by decide
  have c : (8 : Word).toNat = 8 := rfl
  rw [BitVec.toNat_add_of_lt (by omega), c]

theorem Region.step (h : Region s (n+1)) (here : CodeAt program pc loop) (p : s.pc = pc) :
    Steps program s 3 3 (next s (if n = 0 then pc + 12 else pc)) := by
  have valid : zero.res.obligs s := by
    change accessValid (s.getReg .x11 + 0#64) 8 = true
    rw [BitVec.add_zero]
    apply accessValid_of_nat _ _ _ h.aligned
    have := h.distance
    have := h.bound
    omega
  have run := symRun_reloc zero rfl here s p valid
  have tgt : zero.res.pc.eval s =
      if cursor s + 8 ≠ limit s then 4096 else 4108 := by
    simp only [zero.res, E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne]
    rfl
  rw [tgt] at run
  have d := h.distance
  have inc := h.inc
  by_cases short : n = 0
  · have eq : cursor s + 8 = limit s := BitVec.eq_of_toNat_eq (by omega)
    rw [if_neg (not_not.mpr eq), bv_reloc_eq _ _ 12 (by decide)] at run
    rw [if_pos short]
    exact run
  · have ne : cursor s + 8 ≠ limit s := by intro e; rw [e] at inc; omega
    rw [if_pos ne, bv_reloc_eq _ _ 0#64 (by decide), BitVec.add_zero] at run
    rw [if_neg short]
    exact run

theorem Region.after (h : Region s (n+1)) (pc : Word) : Region (next s pc) n := by
  have e : cursor (next s pc) = cursor s + 8 := rfl
  have l : limit (next s pc) = limit s := rfl
  have d := h.distance
  have a := h.aligned
  have b := h.bound
  constructor <;> simp only [e,l,h.inc] <;> omega

theorem Region.prepend (h : Region s (n+1)) (tail : Cleared (next s pc) t) : Cleared s t := by
  refine ⟨fun r hr => (tail.regs r hr).trans (nextRegs s pc r hr),tail.finish,?_⟩
  intro a
  have out := tail.mem a
  have e : cursor (next s pc) = cursor s + 8 := rfl
  have l : limit (next s pc) = limit s := rfl
  rw [reset, e, l, h.inc, nextMem] at out
  rw [reset, out]
  have d := h.distance
  have al := h.aligned
  by_cases ha : a = cursor s
  · subst a
    rw [if_neg (by omega), if_pos rfl, if_pos (by omega)]
  · have ne : a.toNat ≠ (cursor s).toNat := fun eq => ha (BitVec.eq_of_toNat_eq eq)
    rw [if_neg ha]
    split_ifs <;> first | rfl | omega

theorem Region.clear (h : Region s (n+1)) (here : CodeAt program pc loop) (p : s.pc = pc) :
    ∃ t, Steps program s (3*(n+1)) (3*(n+1)) t ∧ t.pc = pc+12 ∧ Cleared s t := by
  induction n generalizing s with
  | zero =>
    have run := h.step here p
    rw [if_pos rfl] at run
    have last := h.after (pc+12)
    refine ⟨_,run,rfl,h.prepend (pc := pc+12) ⟨RegsPreserved.refl _ _, ?_, ?_⟩⟩
    · apply BitVec.eq_of_toNat_eq
      simpa using last.distance
    · intro a
      have := last.distance
      rw [reset, if_neg (by omega)]
  | succ n ih =>
    have run := h.step here p
    rw [if_neg (Nat.succ_ne_zero _)] at run
    obtain ⟨t,tail,ep,clr⟩ := ih (h.after pc) rfl
    exact ⟨_,(run.trans tail).of_eq (by omega) (by omega),ep,h.prepend clr⟩
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u : MachineState} {pc : Word} {n : Nat}

abbrev gate.res : Result :=
  ⟨⟨{ RegFile.init with r9 := (eC 4) }, [], []⟩, (.ite .geu (eR .x10) (eC 4) (eC 0x16c0) (eC 0x1008)), .branch, 2, 2⟩
theorem gate : (symRun {} (words 0x621c 2) 4096 2) = some gate.res := by rfl
abbrev setup.res : Result :=
  ⟨⟨{ RegFile.init with r3 := (eC 0x710c8), r4 := (eC 0x5228), r5 := (eC 0x72000), r8 := (eC 0x720d0), r11 := (eC 80), r12 := (eC 0xb10) }, [], []⟩, (eC 0x1024), .fuel, 9, 9⟩
theorem setup : (symRun {} (words 0x6224 9) 4096 9) = some setup.res := by rfl
abbrev accum.res : Result :=
  ⟨⟨{ RegFile.init with r11 := (eC 0x72000), r12 := (eC 0x720d0) }, [], []⟩, (eC 0x100c), .fuel, 3, 3⟩
theorem accum : (symRun {} (words 0x6254 3) 4096 3) = some accum.res := by rfl

theorem gateSteps (p : s.pc = 0x621c) :
    Steps program s 2 2 (gate.res.st.toState s
      (if (s.getReg .x10).toNat < 4 then 0x6224 else 0x68dc)) := by
  have run := symRun_reloc gate rfl (at_words _ _ (by decide) (by decide) (by decide)) s p trivial
  have tgt : gate.res.pc.eval s =
      if (s.getReg .x10).toNat < 4 then 4104 else 5824 := by
    have d : (4#64).toNat = 4 := rfl
    simp only [gate.res, E.eval, CmpOp.eval, BitVec.ult, Bool.not_eq_true', d]
    by_cases h : (s.getReg .x10).toNat < 4 <;> simp [h]
  rw [tgt] at run
  split_ifs at * <;> exact run

theorem invalid (p : s.pc = 0x621c) (bad : 4 ≤ (s.getReg .x10).toNat) :
    ∃ t, Steps program s 2 2 t ∧ t.pc = 0x68dc ∧ RegsPreserved [.x9] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have run := gateSteps p
  rw [if_neg (by omega)] at run
  exact ⟨_,run,rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩

def startSig (s : MachineState) := setup.res.st.toState (gate.res.st.toState s 0x6224) 0x6248
def startAcc (s : MachineState) := accum.res.st.toState s 0x6260

theorem sigSteps (p : s.pc = 0x621c) (good : (s.getReg .x10).toNat < 4) :
    Steps program s 11 11 (startSig s) := by
  have run := gateSteps p
  rw [if_pos good] at run
  have set := symRun_reloc setup rfl (at_words _ _ (by decide) (by decide) (by decide))
    (gate.res.st.toState s 0x6224) rfl trivial
  exact run.trans set

theorem accSteps (p : s.pc = 0x6254) :
    Steps program s 3 3 (startAcc s) :=
  symRun_reloc accum rfl (at_words _ _ (by decide) (by decide) (by decide)) s p trivial

def clearedMem (s : MachineState) (a : Word) : Word :=
  if a.toNat % 8 = 0 ∧ 0x72000 ≤ a.toNat ∧ a.toNat < 0x720d0 then 0
  else if a.toNat % 8 = 0 ∧ 80 ≤ a.toNat ∧ a.toNat < 2832 then 0
  else s.getMem a

structure Base (s t : MachineState) : Prop where
  ret : t.getReg .x1 = s.getReg .x1
  kept : t.getReg .x2 = s.getReg .x2
  profile : t.getReg .x10 = s.getReg .x10
  field : t.getReg .x3 = 0x710c8
  offset : t.getReg .x4 = 21032
  temp : t.getReg .x5 = 0x72000
  limit : t.getReg .x8 = 0x720d0
  mem : ∀ a, t.getMem a = clearedMem s a

theorem prepare (p : s.pc = 0x621c) (good : (s.getReg .x10).toNat < 4) :
    ∃ t, Steps program s 1124 1124 t ∧ t.pc = 0x626c ∧ Base s t := by
  have sig : Region (startSig s) (343+1) := by
    exact ⟨by change (80 : Word).toNat % 8 = 0; decide,
      by change (80 : Word).toNat + 8*344 = (2832 : Word).toNat; decide,
      by change (2832 : Word).toNat ≤ MEMORY_BYTES; decide⟩
  obtain ⟨u,loop₁,pc₁,clear₁⟩ := sig.clear sig_at rfl
  have acc : Region (startAcc u) (25+1) :=
    ⟨by change (0x72000 : Word).toNat % 8 = 0; decide,
      by change (0x72000 : Word).toNat + 8*26 = (0x720d0 : Word).toNat; decide,
      by change (0x720d0 : Word).toNat ≤ MEMORY_BYTES; decide⟩
  obtain ⟨t,loop₂,pc₂,clear₂⟩ := acc.clear acc_at rfl
  have run := (((sigSteps p good).trans loop₁).trans (accSteps (s := u) pc₁)).trans loop₂
  have pull : RegsPreserved [.x11,.x12] u t :=
    RegsPreserved.trans (SymState.regsPreserved (clob := [.x11,.x12]) (st := accum.res.st)
      rfl u 0x6260) clear₂.regs (by simp) (by simp)
  have regs := clear₁.regs.trans (c := [.x11,.x12]) pull (by simp) (by simp)
  refine ⟨_,run,pc₂,regs .x1 (by decide),regs .x2 (by decide),regs .x10 (by decide),
    regs .x3 (by decide),regs .x4 (by decide),regs .x5 (by decide),regs .x8 (by decide),?_⟩
  intro a
  have m₁ := clear₁.mem a
  have m₂ := clear₂.mem a
  unfold reset at m₁ m₂
  change t.getMem a = if a.toNat % 8 = 0 ∧ 0x72000 ≤ a.toNat ∧ a.toNat < 0x720d0
    then 0 else u.getMem a at m₂
  rw [m₂, m₁]
  rfl
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u : MachineState} {pc : Word} {n : Nat}

abbrev first.res : Result :=
  ⟨⟨{ RegFile.init with r6 := (eC 104), r9 := (eC 0) }, [], []⟩, (.ite .ne (eR .x10) (eC 0) (eC 0x1168) (eC 0x100c)), .branch, 3, 3⟩
theorem first : (symRun {} (words 0x626c 3) 4096 3) = some first.res := by rfl
abbrev second.res : Result :=
  ⟨⟨{ RegFile.init with r9 := (eC 1) }, [], []⟩, (.ite .ne (eR .x10) (eC 1) (eC 0x1164) (eC 0x1008)), .branch, 2, 2⟩
theorem second : (symRun {} (words 0x63d4 2) 4096 2) = some second.res := by rfl
abbrev third.res : Result :=
  ⟨⟨{ RegFile.init with r9 := (eC 2) }, [], []⟩, (.ite .ne (eR .x10) (eC 2) (eC 0x1168) (eC 0x1008)), .branch, 2, 2⟩
theorem third : (symRun {} (words 0x6538 2) 4096 2) = some third.res := by rfl

theorem firstSteps (p : s.pc = 0x626c) :
    Steps program s 3 3 (first.res.st.toState s
      (if s.getReg .x10 ≠ 0 then 0x63d4 else 0x6278)) := by
  have run := symRun_reloc first rfl (at_words 0x626c 3 (by decide) (by decide) (by decide))
    s p trivial
  have tgt : first.res.pc.eval s = if s.getReg .x10 ≠ 0 then 4456 else 4108 := by
    simp only [first.res, E.eval, CmpOp.eval, bne_iff_ne]
    rfl
  rw [tgt] at run
  split_ifs at * <;> exact run

theorem secondSteps (p : s.pc = 0x63d4) :
    Steps program s 2 2 (second.res.st.toState s
      (if s.getReg .x10 ≠ 1 then 0x6538 else 0x63dc)) := by
  have run := symRun_reloc second rfl (at_words 0x63d4 2 (by decide) (by decide) (by decide))
    s p trivial
  have tgt : second.res.pc.eval s = if s.getReg .x10 ≠ 1 then 4452 else 4104 := by
    simp only [second.res, E.eval, CmpOp.eval, bne_iff_ne]
    rfl
  rw [tgt] at run
  split_ifs at * <;> exact run

theorem thirdSteps (p : s.pc = 0x6538) :
    Steps program s 2 2 (third.res.st.toState s
      (if s.getReg .x10 ≠ 2 then 0x66a0 else 0x6540)) := by
  have run := symRun_reloc third rfl (at_words 0x6538 2 (by decide) (by decide) (by decide))
    s p trivial
  have tgt : third.res.pc.eval s = if s.getReg .x10 ≠ 2 then 4456 else 4104 := by
    simp only [third.res, E.eval, CmpOp.eval, bne_iff_ne]
    rfl
  rw [tgt] at run
  split_ifs at * <;> exact run

def dispatchCost (k : Fin 4) := 3 + 2 * min 2 k.val

structure Selected (s t : MachineState) (k : Fin 4) : Prop where
  pc : t.pc = entry k
  regs : RegsPreserved [.x6,.x9] s t
  width : t.getReg .x6 = 104
  mem : t.getMem = s.getMem

theorem select (k : Fin 4) (p : s.pc = 0x626c)
    (prof : s.getReg .x10 = BitVec.ofNat 64 k.val) :
    ∃ t, Steps program s (dispatchCost k) (dispatchCost k) t ∧ Selected s t k := by
  have run := firstSteps p
  let a := first.res.st.toState s 0x63d4
  let b := second.res.st.toState a 0x6538
  have ra : RegsPreserved [.x6,.x9] s a := SymState.regsPreserved rfl s _
  have rb (pc) : RegsPreserved [.x6,.x9] s (second.res.st.toState a pc) :=
    ra.trans (SymState.regsPreserved (clob := [.x6,.x9]) rfl a _) (by simp) (by simp)
  have rc (pc) : RegsPreserved [.x6,.x9] s (third.res.st.toState b pc) :=
    (rb 0x6538).trans (SymState.regsPreserved (clob := [.x6,.x9]) rfl b _) (by simp) (by simp)
  have runB := secondSteps (s := a) rfl
  have runC := thirdSteps (s := b) rfl
  rw [prof] at run
  rw [ra .x10 (by decide), prof] at runB
  rw [show b.getReg .x10 = s.getReg .x10 from rb _ .x10 (by decide), prof] at runC
  fin_cases k
  · exact ⟨_,run,rfl,SymState.regsPreserved rfl s _,rfl,rfl⟩
  · exact ⟨_,run.trans runB,rfl,rb _,rfl,rfl⟩
  · exact ⟨_,(run.trans runB).trans runC,rfl,rc _,rfl,rfl⟩
  · exact ⟨_,(run.trans runB).trans runC,rfl,rc _,rfl,rfl⟩

theorem dispatch (p : s.pc = 0x621c) (k : Fin 4)
    (prof : s.getReg .x10 = BitVec.ofNat 64 k.val) :
    ∃ t, Steps program s (1124+dispatchCost k) (1124+dispatchCost k) t ∧
      t.pc = entry k ∧ Ready t 36 ∧ t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x10 = s.getReg .x10 ∧
      t.getMem = clearedMem s := by
  have ok : (s.getReg .x10).toNat < 4 := by
    rw [prof, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact k.isLt
  obtain ⟨u,init,ep,base⟩ := prepare p ok
  obtain ⟨t,run,sel⟩ := select k ep (base.profile.trans prof)
  exact ⟨_,init.trans run,sel.pc,
    ⟨(sel.regs _ (by decide)).trans base.field, (sel.regs _ (by decide)).trans base.offset,
      (sel.regs _ (by decide)).trans base.temp, sel.width, (sel.regs _ (by decide)).trans base.limit⟩,
    (sel.regs _ (by decide)).trans base.ret,(sel.regs _ (by decide)).trans base.kept,
    (sel.regs _ (by decide)).trans base.profile, sel.mem.trans (funext base.mem)⟩
end
end Alias29.U2752.Signer.PackPrefix
