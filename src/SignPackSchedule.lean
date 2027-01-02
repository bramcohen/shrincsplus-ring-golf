import SignPackProfile

/-! Successful digit calls can carry any invariant on the two memory
images. Each obligation concerns one field with its concrete index and
wire radix. Failures stop at the packer's common fail label. -/
namespace Alias29.U2752.Signer.PackPrefix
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

end Alias29.U2752.Signer.PackPrefix
