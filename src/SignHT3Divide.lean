import SignHT3Select
import Alias29StartDiv

/-! The two division paths of the HT3 sibling loop. Powers of two
divide both limbs directly. The other path first saves the high byte
and then folds it into the quotient with multiplier 131. -/
namespace Alias29.U2752.Signer.Scan.HT3
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup (CODE_divmod_128_64 divmod128_64_spec divmod128Clob)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1300000

abbrev mode.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 0xffffffffffffffff#64))
  let e1 : E := (.bin .and e0 (.reg .x12))
  ⟨⟨{ RegFile.init with r23 := e1 }, [], []⟩, (.ite .eq e1 (.c 0#64) (.c 0x1c00#64) (.c 0x1bf4#64)), .branch, 3, 3⟩
theorem mode : (symRun {} (part 40 3) 0x1be8 3) = some mode.res := by rfl
abbrev strip.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r11 := (.bin .srl (.bin .sll (.reg .x11) (.c 8#64)) (.c 8#64)), r24 := (.bin .srl (.reg .x11) (.c 56#64)) }, [], []⟩, (.c 0x1c00#64), .fuel, 3, 3⟩
theorem strip : (symRun {} (part 43 3) 0x1bf4 3) = some strip.res := by rfl
abbrev callDiv.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x1c04#64) }, [], []⟩, (.c 0x151c#64), .jump, 1, 1⟩
theorem callDiv : (symRun {} (part 46 1) 0x1c00 1) = some callDiv.res := by rfl
abbrev branch.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .eq (.reg .x23) (.c 0#64) (.c 0x1c28#64) (.c 0x1c08#64)), .branch, 1, 1⟩
theorem branch : (symRun {} (part 47 1) 0x1c04 1) = some branch.res := by rfl
abbrev scale.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .mul (.reg .x10) (.c 131#64))
  let e1 : E := (.bin .add e0 (.reg .x24))
  let e2 : E := (.bin .sltu e1 (.reg .x24))
  ⟨⟨{ RegFile.init with r6 := e2, r7 := (.c 131#64), r10 := e1, r11 := (.bin .add (.bin .add (.bin .mul (.reg .x11) (.c 131#64)) (.bin .mulhu (.reg .x10) (.c 131#64))) e2) }, [], []⟩, (.c 0x1c28#64), .fuel, 8, 17⟩
theorem scale : (symRun {} (part 48 8) 0x1c08 8) = some scale.res := by rfl

theorem divide_at : CodeAt image 0x151c CODE_divmod_128_64 :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-- The two code windows fetched during the HT3 walk, up to the call to HT2. -/
structure WalkCode (im : Image) : Prop where
  walk : CodeAt im 0x1b48 code
  div : CodeAt im 0x151c CODE_divmod_128_64

theorem walkCode : WalkCode image := ⟨code_at, divide_at⟩

def regs (s : MachineState) :=
  (s.getReg .x2, s.getReg .x17, s.getReg .x19, s.getReg .x20, s.getReg .x21, s.getReg .x22)

def value (x y : Word) := x.toNat + y.toNat * 2^64
def low (q : Nat) := word (q % 2^64)
def high (q : Nat) := word (q / 2^64)
def test (w : Word) := (w + 0xffffffffffffffff#64) &&& w
def upper (y w : Word) := if test w = 0 then y else (y <<< (8 : Nat)) >>> (8 : Nat)
def quotient (x y w : Word) := value x (upper y w) / w.toNat
def multiplied (x y h : Word) : Word × Word :=
  let lo := x * 131 + h
  let hi := y * 131 + rv64_mulhu x 131
  (lo, hi + if lo.ult h then 1 else 0)
def encoded (x y w : Word) : Word × Word :=
  let q := quotient x y w
  if test w = 0 then (low q, high q) else multiplied (low q) (high q) (y >>> (56 : Nat))

variable {s t : MachineState} {x y w : Word}

theorem div_regs (keep : RegsPreserved divmod128Clob s t) : regs t = regs s := by
  simp only [regs, keep .x2 (by decide), keep .x17 (by decide), keep .x19 (by decide),
    keep .x20 (by decide), keep .x21 (by decide), keep .x22 (by decide)]

private theorem strip_result (s : MachineState) :
    (strip.res.toState s).getReg .x11 = (s.getReg .x11 <<< (8 : Nat)) >>> (8 : Nat) ∧
    (strip.res.toState s).getReg .x24 = s.getReg .x11 >>> (56 : Nat) := by
  simp only [Result.toState_getReg, strip.res, RegFile.get, E.eval, BinOp.eval]
  exact ⟨rfl, rfl⟩

private theorem mode_result (s : MachineState) :
    (mode.res.toState s).getReg .x23 = test (s.getReg .x12) ∧
    (mode.res.toState s).pc = if test (s.getReg .x12) = 0 then 0x1c00 else 0x1bf4 := by
  refine ⟨rfl,?_⟩
  change (if (test (s.getReg .x12) == 0) then 0x1c00#64 else 0x1bf4) = _
  simp only [beq_iff_eq]
  rfl

private theorem adjust {im : Image} (block : CodeAt im 0x1b48 code)
    {f : Word}
    (pc : s.pc = if f = 0 then 0x1c00 else 0x1bf4)
    (flag : s.getReg .x23 = f) :
    ∃ t n, Steps im s n n t ∧ n ≤ 3 ∧ t.pc = 0x1c00 ∧ regs t = regs s ∧ t.mem = s.mem ∧
    t.getReg .x10 = s.getReg .x10 ∧
    t.getReg .x11 = (if f = 0 then s.getReg .x11 else (s.getReg .x11 <<< (8 : Nat)) >>> (8 : Nat)) ∧
    t.getReg .x12 = s.getReg .x12 ∧ t.getReg .x23 = f ∧
    (f ≠ 0 → t.getReg .x24 = s.getReg .x11 >>> (56 : Nat)) := by
  by_cases fast : f = 0
  · rw [if_pos fast] at pc ⊢
    exact ⟨s,0,.refl _,by decide,pc,rfl,rfl,rfl,rfl,rfl,flag,fun h => (h fast).elim⟩
  · rw [if_neg fast] at pc ⊢
    have b : CodeAt im 0x1bf4 (part 43 3) := CodeAt.sub block 43 3 (by decide)
    have more := symRun_sound strip b s pc True.intro
    obtain ⟨mid,top⟩ := strip_result s
    exact ⟨_,3,more,by decide,rfl,rfl,rfl,rfl,mid,rfl,flag,fun _ => top⟩

private theorem prepare {im : Image} (block : CodeAt im 0x1b48 code)
    (pc : s.pc = 0x1be8)
    (lo : s.getReg .x10 = x) (hi : s.getReg .x11 = y) (divisor : s.getReg .x12 = w) :
    ∃ t n, Steps im s n n t ∧ n ≤ 6 ∧ t.pc = 0x1c00 ∧ regs t = regs s ∧ t.mem = s.mem ∧
    t.getReg .x10 = x ∧ t.getReg .x11 = upper y w ∧ t.getReg .x12 = w ∧
    t.getReg .x23 = test w ∧ (test w ≠ 0 → t.getReg .x24 = y >>> (56 : Nat)) := by
  have a : CodeAt im 0x1be8 (part 40 3) := CodeAt.sub block 40 3 (by decide)
  have go := symRun_sound mode a s pc True.intro
  obtain ⟨flag,dest⟩ := mode_result s
  rw [divisor] at flag dest
  obtain ⟨t,n,rest,cap,here,reg,mem,x0,y0,d,f,save⟩ := adjust block dest flag
  have same : (mode.res.toState s).getReg .x11 = y := hi
  rw [same] at y0 save
  exact ⟨t,3+n,go.trans rest,by omega,here,reg,mem,x0.trans lo,y0,d.trans divisor,f,save⟩

private theorem rescale {im : Image} (block : CodeAt im 0x1b48 code)
    (pc : s.pc = 0x1c04)
    (lo : s.getReg .x10 = low (quotient x y w)) (hi : s.getReg .x11 = high (quotient x y w))
    (flag : s.getReg .x23 = test w) (saved : test w ≠ 0 → s.getReg .x24 = y >>> (56 : Nat)) :
    ∃ t n c, Steps im s n c t ∧ n ≤ 9 ∧ c ≤ 18 ∧ t.pc = 0x1c28 ∧ regs t = regs s ∧ t.mem = s.mem ∧
      (t.getReg .x10, t.getReg .x11) = encoded x y w := by
  have a : CodeAt im 0x1c04 (part 47 1) := CodeAt.sub block 47 1 (by decide)
  have b : CodeAt im 0x1c08 (part 48 8) := CodeAt.sub block 48 8 (by decide)
  have go := symRun_sound branch a s pc True.intro
  let u := branch.res.toState s
  have dest : u.pc = if test w = 0 then 0x1c28 else 0x1c08 := by
    change (if (s.getReg .x23 == 0) then 0x1c28#64 else 0x1c08) = _
    simp only [flag, beq_iff_eq]
    rfl
  unfold encoded
  dsimp only
  by_cases fast : test w = 0
  · rw [if_pos fast] at dest ⊢
    exact ⟨u,1,1,go,by decide,by decide,dest,rfl,rfl,Prod.ext lo hi⟩
  · have more := symRun_sound scale b u (dest.trans (if_neg fast)) True.intro
    refine ⟨_,9,18,go.trans more,by decide,by decide,rfl,rfl,rfl,?_⟩
    rw [if_neg fast,← lo,← hi,← saved fast]
    rfl

theorem divide_of_code {im : Image} (prog : WalkCode im)
    (pc : s.pc = 0x1be8)
    (lo : s.getReg .x10 = x) (hi : s.getReg .x11 = y) (divisor : s.getReg .x12 = w)
    (pos : 0 < w.toNat) (small : w.toNat < 2^63) :
    ∃ t n c, Steps im s n c t ∧ n ≤ 664 ∧ c ≤ 679 ∧
      t.pc = 0x1c28 ∧ regs t = regs s ∧ t.mem = s.mem ∧
      (t.getReg .x10, t.getReg .x11) = encoded x y w := by
  obtain ⟨u,i,a,ic,up,ur,um,x0,y0,d0,flag,save⟩ := prepare prog.walk pc lo hi divisor
  have here : CodeAt im 0x1c00 (part 46 1) := CodeAt.sub prog.walk 46 1 (by decide)
  have call := symRun_sound callDiv here u up True.intro
  let v := callDiv.res.toState u
  have d : v.getReg .x12 = word w.toNat := by rw [word,BitVec.ofNat_toNat]; exact d0
  obtain ⟨z,n,c,nc,cc,run,ret,q,r,_,keep,mem⟩ := divmod128_64_spec prog.div v rfl
    x (upper y w) w.toNat pos small x0 y0 d
  have same : z.mem = v.mem := funext mem
  obtain ⟨t,j,dur,b,jc,dc,tp,tr,tm,out⟩ := rescale prog.walk (x := x) (y := y) (w := w) (s := z)
    (ret.trans (by rw [show v.getReg .x1 = 0x1c04 from rfl]; decide)) q r ((keep _ (by decide)).trans flag)
    (fun h => (keep _ (by decide)).trans (save h))
  exact ⟨_,i+1+n+j,i+1+c+dur,((a.trans call).trans run).trans b,by omega,by omega,tp,
    tr.trans ((div_regs keep).trans ur),tm.trans (same.trans um),out⟩

theorem divide (pc : s.pc = 0x1be8)
    (lo : s.getReg .x10 = x) (hi : s.getReg .x11 = y) (divisor : s.getReg .x12 = w)
    (pos : 0 < w.toNat) (small : w.toNat < 2^63) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 664 ∧ c ≤ 679 ∧
      t.pc = 0x1c28 ∧ regs t = regs s ∧ t.mem = s.mem ∧
      (t.getReg .x10, t.getReg .x11) = encoded x y w :=
  divide_of_code walkCode pc lo hi divisor pos small

#print axioms divide
end Alias29.U2752.Signer.Scan.HT3
