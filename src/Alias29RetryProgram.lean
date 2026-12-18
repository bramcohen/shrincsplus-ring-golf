import Alias29RetryState
import Alias29Cycles

namespace Alias29.Images.Loop
open Digest Hot Retry ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
noncomputable section
set_option maxHeartbeats 100000
set_option maxRecDepth 3000

abbrev Sig := Bytes 2755
inductive Status where
  | stop
  | won (b : Sig)
  | miss (m : Miss)
abbrev Body := Word → Accepted → OracleComp HashSpec Status
def left (n : Nat) (i j : Word) := i.toNat+n-(j.toNat+1)

def respond (step : Body) (go : Hot.Filter → Nat → Word → OracleComp HashSpec (Option Sig))
    (s : Hot.Filter) (n : Nat) (i : Word) (o : Decision) : OracleComp HashSpec (Option Sig) :=
  match o with
  | none => pure none
  | some (j,a) =>
    if ha : good (limbs (answer a)) then
      let x : Accepted := ⟨answer a,ha⟩
      step j x >>= fun
        | .stop => pure none
        | .won sig => pure (some sig)
        | .miss m => go (update s x m) (left n i j) (j+1)
    else pure none

def program (step : Body) (q : Word → Query) : Nat → Hot.Filter → Nat → Word → OracleComp HashSpec (Option Sig)
  | 0,_,_,_ => pure none
  | _+1,_,0,_ => pure none
  | k+1,s,n+1,i => scan q (fun a => s.pick (answer a)) (n+1) i >>=
      respond step (program step q k) s (n+1) i

def Won (t : MachineState) (b : Sig) := fetch Sign.image t = some (.base .ECALL) ∧
    t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readOutput candidate.sizes candidate.layout .sign t = b
def Done (t : MachineState) : Option Sig → Prop
  | none => Halted t
  | some b => Won t b

def Budget (n k : Nat) (c : ExecCost) :=
  c.blocks ≤ n+k*7431667 ∧ c.calls ≤ c.blocks ∧
  c.cycles ≤ 130*c.blocks + 118*n + k*992066495
def fuel (n k : Nat) := 119*n + k*(130*7431667+992066495)
def stepFuel := 130*7431667+992066495-596
def StepBudget (c : ExecCost) :=
  c.blocks ≤ 7431667 ∧ c.calls ≤ c.blocks ∧ c.cycles ≤ 130*c.blocks + (992066495-596)
def ScanBudget (c : ExecCost) :=
  c.blocks = c.calls ∧ c.steps ≤ 570+119*c.calls ∧ c.cycles ≤ 570+248*c.calls

def Post (n k : Nat) (t : MachineState) (o : Option Sig) (c : ExecCost) :=
  Done t o ∧ Budget n k c
def Guard := MachineState → Prop
def Recover (P : Guard) (t : MachineState) :=
  ∀ z : MachineState, z.getReg .x2 = t.getReg .x2 → clean t z → P z
def ResultOf (P : Guard) (q : Word → Query) (s : Hot.Filter) (n k : Nat)
    (i : Word) (x : Accepted) (t : MachineState) : Status → Prop
  | .stop => Halted t
  | .won b => Won t b
  | .miss m => Missed q s (n+1) (k+1) i x m t ∧ Recover P t

def Implements (step : Body) (q : Word → Query) (P : Guard) :=
  ∀ (t : MachineState) (s : Hot.Filter) (n k : Nat) (i : Word) (x : Accepted),
    State q s (n+1) (k+1) i t → s.pick x.val = true →
    (∃ u z, P u ∧ Caller.Same u z ∧ Caller.Signed z t x ∧ z.getReg .x18 = i ∧
      answer (raw z) = x.val) →
    SimRun Sign.image t (step i x) stepFuel
      (fun w o c => ResultOf P q s n k i x w o ∧ StepBudget c)

theorem retryGuard {P : Guard} {q : Word → Query} {s : Hot.Filter} {n k : Nat}
    {i : Word} {x : Accepted} {m : Miss} {u : MachineState}
    (rm : Missed q s (n+1) (k+1) i x m u) (keep : Recover P u) :
    ∃ j t, Steps Sign.image u j j t ∧ j ≤ 26 ∧
      ((ReadyAt q (update s x m) n k (i+1) t ∧ P t) ∨ ((n=0 ∨ k=0) ∧ Halted t)) := by
  obtain ⟨l,t,h,hl,hp,e,a,b⟩ := report u s (Fields.coord x).2.2.2 (Fields.coord x).2.2.1 m
    rm.hp rm.row rm.slot rm.masks
  have r := shiftMiss rm.toState e a b
  obtain ⟨p,z,g,hp',ad⟩ := Retry.count t n k hp r.count
  refine ⟨_,_,h.trans g,by omega,?_⟩
  rcases ad with next|⟨eq,halt,x5,x10,_⟩
  · have h2 : t.getReg .x2 = u.getReg .x2 := congrArg Prod.fst e
    have hm : z.mem = t.mem := next.2.2.2.1
    exact Or.inl ⟨advance r next,keep z (next.2.2.2.2.1.trans h2)
      (fun v hv => (congrFun hm v).trans (a v hv))⟩
  · exact Or.inr ⟨eq,halt,x5,x10⟩

theorem fixed :
    fuel (2^26) 26 + (130*Cycles.once+Cycles.onceAux) < 2^36 ∧
    130*((2^26)+26*7431667)+118*(2^26)+26*992066495+130*Cycles.once+Cycles.onceAux
      ≤ Cycles.sign (2^26) 26 := by decide +kernel
#print axioms fixed
#print axioms retryGuard
end
end Alias29.Images.Loop
