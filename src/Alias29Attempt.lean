import Alias29RetryLoop
namespace Alias29.Images.Loop
open Digest Hot Retry ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
noncomputable section
set_option maxHeartbeats 100000
set_option maxRecDepth 3500

def preFuel := 130*1633358 + 206597741
def treeFuel := 130*5798309 + 785376754

def PreCost (c : ExecCost) := c.calls ≤ c.blocks ∧ c.blocks ≤ 1633358 ∧
  c.cycles ≤ 130*c.blocks + 206597741
def TreeCost (c : ExecCost) := c.calls ≤ c.blocks ∧ c.blocks ≤ 5798309 ∧
  c.cycles ≤ 130*c.blocks + 785376754

structure Start (P : Guard) (q : Word → Query) (s : Hot.Filter)
    (n k : Nat) (i : Word) (x : Accepted) (t : MachineState) : Prop where
  state : State q s (n+1) (k+1) i t
  pick : s.pick x.val = true
  source : ∃ u z, P u ∧ Caller.Same u z ∧ Caller.Signed z t x ∧ z.getReg .x18 = i ∧
      answer (raw z) = x.val
theorem Start.pc {P q s n k i x t} (g : Start P q s n k i x t) : t.pc = 5056#64 := by
  obtain ⟨_,_,_,_,h,_⟩ := g.source
  exact h.1

def packEntry (u : MachineState) := st280 (st243 u)
def treeEntry (u : MachineState) := st242 (st241 u)

theorem enterPre (s : MachineState) (hp : s.pc = 5056#64) :
    Steps Sign.image s 1 1 (st240 s) ∧ (st240 s).pc = Sign.PC_CODE_hs_pre0 ∧
      (st240 s).getReg .x1 = 5060#64 := ⟨run240 s hp True.intro,rfl,rfl⟩
theorem enterTree (s : MachineState) (hp : s.pc = 5060#64) (hv : s.getReg .x16 = 1#64) :
    Steps Sign.image s 2 2 (treeEntry s) ∧ (treeEntry s).pc = Sign.PC_CODE_ht_sign ∧
      (treeEntry s).getReg .x1 = 5068#64 := by
  have p : (st241 s).pc = if s.getReg .x16 == 0#64 then 5180#64 else 5064#64 := rfl
  rw [hv] at p
  exact ⟨(run241 _ hp True.intro).trans (run242 _ p True.intro),rfl,rfl⟩
theorem enterPack (s : MachineState) (hp : s.pc = 5068#64) (hv : s.getReg .x10 = -1) :
    Steps Sign.image s 2 2 (packEntry s) ∧ (packEntry s).pc = Sign.PC_CODE_pack_sig ∧
      (packEntry s).getReg .x1 = 5220#64 := by
  have p := pc243 s
  rw [hv,if_pos (by decide)] at p
  exact ⟨(run243 _ hp True.intro).trans (run280 _ p True.intro),rfl,rfl⟩

def PackOk (pack : MachineState → Sig → Prop) :=
  ∀ t b, pack t b → t.pc = Sign.PC_CODE_pack_sig → t.getReg .x1 = 5220#64 →
    ∃ j c v, Steps Sign.image t j c v ∧ j ≤ 80000 ∧ c ≤ 80000 ∧ v.pc = 5220#64 ∧
      readOutput candidate.sizes candidate.layout .sign v = b

def TreeResult (P : Guard) (q : Word → Query) (s : Hot.Filter) (n k : Nat) (i : Word)
    (x : Accepted) (pack : MachineState → Sig → Prop) (t : MachineState) : Status → Prop
  | .stop => t.pc = 5068#64 ∧ t.getReg .x10 = 4#64
  | .won b => t.pc = 5068#64 ∧ t.getReg .x10 = -1 ∧ pack (packEntry t) b
  | .miss m => m ≠ .leaf ∧ ResultOf P q s n k i x t (.miss m)

variable {A : Type}
structure Contracts (pre : Word → Accepted → OracleComp HashSpec (Option A))
    (tree : Word → Accepted → A → OracleComp HashSpec Status)
    (q : Word → Query) (P : Guard)
    (prepared : Word → Accepted → A → MachineState → Prop)
    (pack : MachineState → Sig → Prop) : Prop where
  first : ∀ s n k i x t, Start P q s n k i x t →
    SimRun Sign.image (st240 t) (pre i x) preFuel
      (fun u a c => PreCost c ∧ match a with
        | none => ResultOf P q s n k i x u (.miss .leaf)
        | some b => u.pc = 5060#64 ∧ u.getReg .x16 = 1#64 ∧ State q s (n+1) (k+1) i (treeEntry u) ∧ prepared i x b (treeEntry u))
  second : ∀ s n k i x t a u, Start P q s n k i x t →
    prepared i x a u → u.pc = Sign.PC_CODE_ht_sign → u.getReg .x1 = 5068#64 →
    State q s (n+1) (k+1) i u →
    SimRun Sign.image u (tree i x a) treeFuel
      (fun z b c => TreeCost c ∧ TreeResult P q s n k i x pack z b)
  last : PackOk pack

theorem terminal {pack : MachineState → Sig → Prop} {P q s n k i x} {t : MachineState} {o : Status}
    (cp : PackOk pack) (h : TreeResult P q s n k i x pack t o) :
    ∃ j c z, Steps Sign.image t j c z ∧ j ≤ 80004 ∧ c ≤ 80004 ∧ ResultOf P q s n k i x z o := by
  cases o with
  | miss m => exact ⟨_,_,_,Steps.refl t,by decide,by decide,h.2⟩
  | stop =>
    have g := run243 t h.1 True.intro
    have p := pc243 t
    rw [h.2,if_neg (by decide)] at p
    have g1 := run244 _ p True.intro
    have p' := pc244 (st243 t)
    rw [show (st243 t).getReg .x10 = 4#64 from h.2,if_pos (by decide)] at p'
    exact ⟨_,_,_,(g.trans g1).trans (run277 _ p' True.intro),by decide,by decide,call277 _,rfl,rfl⟩
  | won b =>
    obtain ⟨a,hp,h1⟩ := enterPack t h.1 h.2.1
    obtain ⟨l,c,v,run,hl,hc,pc,eq⟩ := cp _ _ h.2.2 hp h1
    exact ⟨_,_,_,(a.trans run).trans (run281 v pc True.intro),by omega,by omega,call281 v,rfl,rfl,eq⟩
#print axioms terminal
end
end Alias29.Images.Loop
