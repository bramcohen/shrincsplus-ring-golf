import Alias29TreeLoop
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
noncomputable section
set_option maxHeartbeats 110000
set_option maxRecDepth 3600

structure SearchCall (m : Mode) (t : MachineState) : Prop where
  pc : t.pc = m.ms_search
  ret : t.getReg .x1 = pos m 74
  profile : t.getReg .x10 = BitVec.ofNat 64 m.profilePtr
  heap : t.getReg .x11 = 327680
  index : t.getReg .x12 = 0

variable {A : Type} {d : Plan A} {m : Mode} {sk : SecretKey} {s t u : MachineState} {xs : List Value}
variable {ctx : A → MachineState → Prop}
theorem searchStart (h : Inv m sk s t 412 xs) (pc : t.pc = pos m 70) :
    ∃ u, Steps m.image t 4 4 u ∧ SearchCall m u ∧ Inv m sk s u 412 xs := by
  obtain ⟨a,b,c,_⟩ := m.feasible
  obtain ⟨v,k,p,r,e,f,hp,ind⟩ := trT_spec m t pc h.regs a c
  have g := jump73 (m:=m) (s:=v) p
  exact ⟨_,k.trans g,⟨rfl,rfl,f.trans h.profile,hp,ind⟩,
    h.eqMem (regsCall (h.regs.keep r (by decide))) e⟩

theorem preservesResult {w : Pk.Top} (h : Pk.KgResult t w) (x : u.getReg .x10 = t.getReg .x10)
    (e : ∀ a, u.getMem a = t.getMem a) : Pk.KgResult u w := by
  cases w with
  | none => exact x.trans h
  | some q =>
    obtain ⟨a,l,r⟩ := h
    exact ⟨x.trans a,⟨(e _).trans l.1,(e _).trans l.2.1,(e _).trans l.2.2⟩,
       (e _).trans r.1,(e _).trans r.2.1,(e _).trans r.2.2⟩

def searchFuel := 130*101364+66095278
structure Search (d : Plan A) (ctx : A → MachineState → Prop) (m : Mode)
    (find : List Value → OracleComp HashSpec (Option A)) : Prop where
  call : ∀ u ys, SearchCall m u → u.getReg .x2 = BitVec.ofNat 64 m.frame → At u m.profilePtr profile →
    ys.length = 412 → AllLegal ys → Leaves u ys →
    SimRun m.image u (find ys) searchFuel (fun v o c => v.pc = pos m 74 ∧
      v.getReg .x2 = BitVec.ofNat 64 m.frame ∧ Fixed m u v ∧ Pk.KgResult v (project d o) ∧
      (∀ a, o = some a → ctx a v) ∧ Cash c 101364 66095278)
  same : ∀ a v z, ctx a v → (∀ x, z.getMem x = v.getMem x) → ctx a z

variable {find : List Value → OracleComp HashSpec (Option A)}
theorem searchRun (sub : Search d ctx m find) (h : Inv m sk s t 412 xs) (legal : AllLegal xs) (pc : t.pc = pos m 70) :
    SimRun m.image t (find xs) (4+searchFuel+13) (fun z o c =>
      z.pc = m.ret ∧ Pk.KgResult z (project d o) ∧ (m = .sign → keep s z ∧ ∀ a, o = some a → ctx a z) ∧
      Cash c 101364 66095295) := by
  obtain ⟨u,k,call,hu⟩ := searchStart h pc
  have g := sub.call u xs call hu.regs.r2 hu.data.masks hu.len legal hu.leaves
  refine SimRun.then_steps_var (M:=13) (SimRun.steps_then k g) ?_
  rintro v o c ⟨f,⟨pv,sp,fr,res,co,fee⟩,_,rfl⟩ _
  obtain ⟨al,_,bound,_⟩ := m.feasible
  obtain ⟨z,ret,pz,r,e,_,regs⟩ := trX_spec m v pv sp al bound
  have saved : z.getReg .x1 = m.ret :=
    (regs (.x1,0) (by decide)).trans ((fr _ (by cases m <;> unfold fixedRange <;> decide)).trans hu.ret)
  rw [saved,show m.ret &&& ~~~1#64 = m.ret by cases m <;> decide] at pz
  refine ⟨13,13,z,le_rfl,ret,pz,preservesResult res (r _ (by decide)) e,?_,?_⟩
  · intro eq
    refine ⟨?_,fun a ha => sub.same a v z (co a ha) e⟩
    intro x hx
    refine (e x).trans ((fr x ?_).trans (hu.signed eq x hx))
    subst m
    unfold fixedRange
    change _ ∨ _ ∨ _ ∨ 16736144 ≤ x.toNat
    omega
  · unfold Cash at *
    simp only [ExecCost.add]
    omega

#print axioms searchRun
end
end Alias29.Images.Tree
