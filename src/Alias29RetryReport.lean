import Alias29RetryMasks
namespace Alias29.Images.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxHeartbeats 80000
set_option maxRecDepth 3300
inductive Miss where
  | leaf
  | branch
  | suffix
  | top
  deriving DecidableEq

def Miss.code : Miss → Word
  | .leaf => 0
  | .branch => 1
  | .suffix => 2
  | .top => 3

def start (s : MachineState) (m : Miss) :=
  match m with
  | .leaf => s.pc = 5060#64 ∧ s.getReg .x16 = 0#64
  | q => s.pc = 5068#64 ∧ s.getReg .x10 = q.code

def Miss.update (r : Fin 412) (y : Fin 512) (f : Hot.Filter) : Miss → Hot.Filter
  | .leaf | .branch => f
  | .suffix => fill f r y
  | .top => disable f r

def regs (s : MachineState) :=
  (s.getReg .x2,s.getReg .x8,s.getReg .x9,s.getReg .x18,s.getReg .x19,s.getReg .x20,s.getReg .x21,
    s.getReg .x22,s.getReg .x23)
def clean (s t : MachineState) :=
  ∀ a : Word, (a.toNat < 393216 ∨ 423680 ≤ a.toNat) → t.getMem a = s.getMem a
theorem safe {s t : MachineState} {b x : Nat} (l : Legal b x)
    (h : t.mem = set s.mem (BitVec.ofNat 64 b) (BitVec.ofNat 64 x)) : clean s t := by
  intro a ha
  have e : a ≠ addr (BitVec.ofNat 64 b) (BitVec.ofNat 64 x) := by
    intro eq
    rw [eq,address _ _ l.range.1 l.range.2] at ha
    unfold Legal at l;omega
  unfold MachineState.getMem
  rw [h,set]
  dsimp only
  rw [if_neg e]

theorem pc243 (s : MachineState) :
    (st243 s).pc = if BitVec.slt (s.getReg .x10) 0 then 5216#64 else 5072#64 := rfl
theorem pc244 (s : MachineState) :
    (st244 s).pc = if s.getReg .x10 == 4#64 then 5204#64 else 5080#64 := rfl
theorem pc246 (s : MachineState) :
    (st246 s).pc = if s.getReg .x10 != 3#64 then 5128#64 else 5088#64 := rfl
theorem pc258 (s : MachineState) :
    (st258 s).pc = if s.getReg .x10 != 2#64 then 5180#64 else 5136#64 := rfl

theorem report (s : MachineState) (f : Hot.Filter) (r : Fin 412) (y : Fin 512) (m : Miss)
    (hp : start s m) (hr : s.getReg .x24 = BitVec.ofNat 64 r.val)
    (hy : s.getReg .x25 = BitVec.ofNat 64 y.val) (h : Matches s f) :
    ∃ k t, Steps Sign.image s k k t ∧ k ≤ 18 ∧ t.pc = 5180#64 ∧ regs t = regs s ∧
      clean s t ∧ Matches t (m.update r y f) := by
  cases m with
  | leaf =>
    have p : (st241 s).pc = if s.getReg .x16 == 0#64 then 5180#64 else 5064#64 := rfl
    rw [hp.2] at p
    exact ⟨_,_,run241 s hp.1 True.intro,by decide,p,rfl,fun _ _ => rfl,h⟩
  | branch =>
    have a : s.pc = 5068#64 := hp.1
    have h10 : s.getReg .x10 = 1#64 := hp.2
    have g := run243 s a True.intro
    have p := pc243 s
    rw [h10] at p
    have g1 := g.trans (run244 _ p True.intro)
    have p1 := pc244 (st243 s)
    rw [show (st243 s).getReg .x10 = 1#64 from h10] at p1
    have g2 := g1.trans (run246 _ p1 True.intro)
    let u := st246 (st244 (st243 s))
    have p2 := pc246 (st244 (st243 s))
    rw [show (st244 (st243 s)).getReg .x10 = 1#64 from h10] at p2
    have g3 := g2.trans (run258 u p2 True.intro)
    have p3 := pc258 u
    rw [show u.getReg .x10 = 1#64 from h10] at p3
    exact ⟨_,_,g3,by decide,p3,rfl,fun _ _ => rfl,h⟩
  | suffix =>
    have a : s.pc = 5068#64 := hp.1
    have h10 : s.getReg .x10 = 2#64 := hp.2
    have g := run243 s a True.intro
    have p := pc243 s
    rw [h10] at p
    have g1 := g.trans (run244 _ p True.intro)
    have p1 := pc244 (st243 s)
    rw [show (st243 s).getReg .x10 = 2#64 from h10] at p1
    have g2 := g1.trans (run246 _ p1 True.intro)
    let u := st246 (st244 (st243 s))
    have p2 := pc246 (st244 (st243 s))
    rw [show (st244 (st243 s)).getReg .x10 = 2#64 from h10] at p2
    have g3 := g2.trans (run258 u p2 True.intro)
    have p3 := pc258 u
    rw [show u.getReg .x10 = 2#64 from h10] at p3
    obtain ⟨g4,p4,em⟩ := slotWrite (st258 u) r y p3 hr hy
    exact ⟨_,_,g3.trans g4,by decide,p4,rfl,
      safe (b:=397312) (x:=512*r.val+y.val) (Or.inr ⟨rfl,by omega⟩) em,
      inserted (s:=s) (t:=st260 (st258 u)) (f:=f) h rfl rfl r y em⟩
  | top =>
    have a : s.pc = 5068#64 := hp.1
    have h10 : s.getReg .x10 = 3#64 := hp.2
    have g := run243 s a True.intro
    have p := pc243 s
    rw [h10] at p
    have g1 := g.trans (run244 _ p True.intro)
    have p1 := pc244 (st243 s)
    rw [show (st243 s).getReg .x10 = 3#64 from h10] at p1
    have g2 := g1.trans (run246 _ p1 True.intro)
    let u := st246 (st244 (st243 s))
    have p2 := pc246 (st244 (st243 s))
    rw [show (st244 (st243 s)).getReg .x10 = 3#64 from h10] at p2
    obtain ⟨g3,p3,em⟩ := rowWrite u r p2 hr
    exact ⟨_,_,g2.trans g3,by decide,p3,rfl,safe (b:=393216) (x:=r.val) (Or.inl ⟨rfl,r.isLt⟩) em,
      changed (s:=s) (t:=st248 u) (f:=f) h rfl rfl r em⟩
#print axioms report
end Alias29.Images.Retry
