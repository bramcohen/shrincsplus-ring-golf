import Alias29TreeCalls
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
noncomputable section
set_option maxHeartbeats 125000
set_option maxRecDepth 3800

def Legal (v : Value) := v.2.2.toNat < 2
def AllLegal (xs : List Value) := ∀ v ∈ xs, Legal v
def Cash (c : ExecCost) (blocks aux : Nat) :=
  c.blocks ≤ blocks ∧ c.calls ≤ c.blocks ∧ c.cycles ≤ 130*c.blocks+aux
structure Routines where
  coeff : Nat → OracleComp HashSpec (List Nat)
  node : Nat → List Nat → OracleComp HashSpec Value
  taped : MachineState → Nat → List Nat → Prop
  retains : ∀ {s t j xs}, CoeffSame s t → taped s j xs → taped t j xs

def refresh (i : Nat) := if i%12=0 then 1 else 0
def prepFuel (i : Nat) := 6+210022*refresh i
def Routines.prepare (d : Routines) (i : Nat) (old : List Nat) : OracleComp HashSpec (List Nat) :=
  if i%12=0 then d.coeff (i/12) else pure old
def Warm (d : Routines) (s : MachineState) (i : Nat) (old : List Nat) :=
  i%12 ≠ 0 → s.getReg .x23 = coefBufA ∧ d.taped s (i/12) old

structure Parts (d : Routines) (m : Mode) (sk : SecretKey) : Prop where
  setup : ∀ i t, i < 412 → i%12 = 0 → Regs m i t → Static t sk m.metaPtr m.profilePtr → CoefCall m i t →
    SimRun m.image t (d.coeff (i/12)) 210000 (fun u co c =>
      u.pc = pos m 33 ∧ Regs m i u ∧ u.getReg .x23 = coefBufA ∧ d.taped u (i/12) co ∧
      Fixed m t u ∧ Cells t u ∧ Cash c 13 210000)
  leaf : ∀ i t co, i < 412 → Regs m i t → Static t sk m.metaPtr m.profilePtr → LeafCall m i t →
    d.taped t (i/12) co → SimRun m.image t (d.node i co) 60500 (fun u v c =>
      u.pc = pos m 51 ∧ Regs m i u ∧ u.getReg .x23 = coefBufA ∧ CoeffSame t u ∧
      Fixed m t u ∧ Cells t u ∧ value u = v ∧ Legal v ∧ Cash c 927 74400)

variable {d : Routines} {m : Mode} {sk : SecretKey} {s t : MachineState} {i : Nat} {xs : List Value}
    {old co : List Nat}

theorem prepRound (p : Parts d m sk) (h : Inv m sk s t i xs) (hi : i < 412)
    (pc : t.pc = pos m 20) (w : Warm d t i old) :
    SimRun m.image t (d.prepare i old) (prepFuel i) (fun u co c =>
      u.pc = pos m 33 ∧ Inv m sk s u i xs ∧ u.getReg .x23 = coefBufA ∧ d.taped u (i/12) co ∧
      Cash c (13*refresh i) (prepFuel i)) := by
  unfold Routines.prepare prepFuel refresh
  by_cases z : i%12=0
  · simp only [if_pos z]
    obtain ⟨u,k,req,hu⟩ := coef h pc hi z
    refine (SimRun.steps_then k (p.setup i u hi z hu.regs hu.data req)).conseq (by decide) ?_
    rintro v a c ⟨f,⟨pv,r,x,ta,fr,cs,cost⟩,_,rfl⟩ _
    refine ⟨pv,hu.move r fr cs,x,ta,?_⟩
    unfold Cash at *
    simp only [ExecCost.add]
    omega
  · simp only [if_neg z]
    obtain ⟨u,k,p',hu,x,e⟩ := skip h pc hi z
    refine (SimRun.of_steps_val old k).conseq (by decide) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨p',hu,x.trans (w z).1,d.retains e (w z).2,by unfold Cash;decide⟩

theorem oneLeaf (p : Parts d m sk) (h : Inv m sk s t i xs) (hi : i < 412)
    (pc : t.pc = pos m 33) (x : t.getReg .x23 = coefBufA) (tape : d.taped t (i/12) co) :
    SimRun m.image t (d.node i co) 60537 (fun u v c =>
      u.pc = nextPC m (i+1) ∧ Inv m sk s u (i+1) (xs++[v]) ∧
      Warm d u (i+1) co ∧ Legal v ∧ Cash c 927 74437) := by
  obtain ⟨u,k,call,hu,e⟩ := leaf h pc hi x
  have g := p.leaf i u co hi hu.regs hu.data call (d.retains e tape)
  refine SimRun.then_steps_var (M:=26) (SimRun.steps_then k g) ?_
  rintro v a c ⟨f,⟨pv,r,ptr,cv,fr,cs,rfl,ok,cost⟩,_,rfl⟩ _
  obtain ⟨z,l,pz,hz,cz,rx⟩ := place (hu.move r fr cs) hi pv
  refine ⟨26,26,z,le_rfl,l,pz,hz,?_,ok,?_⟩
  · intro ne
    rw [show (i+1)/12 = i/12 by omega]
    exact ⟨rx.trans ptr,d.retains cz (d.retains cv (d.retains e tape))⟩
  · unfold Cash at *
    simp only [ExecCost.add]
    omega
#print axioms oneLeaf
end
end Alias29.Images.Tree
