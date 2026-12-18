import Alias29RetainWalk
import Alias29SrExecution
namespace Alias29.Images.Tree.Retain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp FieldTree
open SparseAt (addr)
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 175000
variable {m : Mode} {sk : SecretKey} {s t u : MachineState} {i : Nat} {xs : List Value}
open FieldTree.Sr
theorem search (sk : SecretKey) (step : Picked → BitVec 256 → Loop.Body)
    (msrun : MsSpec3 m.image m.ms_search) :
    ∀ u ys, SearchCall m u → u.getReg .x2 = BitVec.ofNat 64 m.frame → At u m.profilePtr profile →
      ys.length = 412 → AllLegal ys → Leaves u ys →
      SimRun m.image u (searchTop ys) searchFuel (fun v o c => v.pc = pos m 74 ∧
        v.getReg .x2 = BitVec.ofNat 64 m.frame ∧ Fixed m u v ∧ Pk.KgResult v (project (plan sk step) o) ∧
        (∀ a, o = some a → Picked.At a v ∧ a.leaves = ys) ∧ Same 412 u v ∧ Cash c 101364 66095278) := by
    intro u ys h sp a len legal leaves
    have run := msrun u (htCtx 3 0 (ys.map toNode)) (htShape 3) 9 3 0 (BitVec.ofNat 64 m.profilePtr) 327680 h.pc
      (.ht 3 0 _ (by decide) (by decide)) rfl (topPage a)
      (by cases m <;> decide) (by rw [sp]; cases m <;> decide) (by cases m <;> decide)
      (by decide) (by decide) (by decide) (pairInputs leaves legal len)
      (by unfold StackMS;rw [sp];cases m <;> decide) h.profile h.heap h.index
    refine (SimRun.map (Option.map (Picked.mk ys)) run).conseq (by rw [hard3];decide) ?_
    rintro v _ c ⟨o,⟨r,cost,got⟩,rfl⟩ _
    have safe : Safe u v := r.2.2
    have pc : v.pc = pos m 74 := by rw [r.1,h.ret];cases m <;> decide
    have cash : Cash c 101364 66095278 := by
      rw [hard3] at cost
      exact ⟨cost.2.1,cost.2.2.le,cost.1⟩
    refine ⟨pc,(r.2.1 .x2 (by decide)).trans sp,fun x e => safePlaces safe sp x (.inl e),?_,?_,?_,cash⟩
    · cases o with
      | none => exact got
      | some p =>
        have g : v.getReg .x10 = 1#64 ∧ PairAt v 327680 (htShape 3) p := got
        exact ⟨g.1,bothPicked g.2⟩
    · intro p e
      cases o with
      | none => contradiction
      | some q =>
        have g : v.getReg .x10 = 1#64 ∧ PairAt v 327680 (htShape 3) q := got
        have eq : Picked.mk ys q = p := Option.some.inj e
        subst p
        exact ⟨⟨len,legal,safe.leaves sp len leaves,g.2⟩,rfl⟩

    · intro a lo hi
      exact safePlaces safe sp a (Or.inr (Or.inr ⟨lo,hi⟩))

theorem done (e : MsSpec3 m.image m.ms_search) (h : Inv m sk s t 412 xs)
    (all : AllLegal xs) (pc : t.pc = pos m 70) :
    SimRun m.image t (searchTop xs) (4+searchFuel+13) (fun z o c =>
      z.pc = m.ret ∧ Pk.KgResult z (project (plan sk fun _ _ _ _ => pure .stop) o) ∧
      (m = .sign → keep s z ∧ ∀ a, o = some a → Picked.At a z ∧ a.leaves = xs) ∧ z.getReg .x2 = BitVec.ofNat 64 (m.frame+112) ∧ Same 412 t z ∧ Cash c 101364 66095295) := by
  obtain ⟨u,k,call,hu,eh⟩ := searchStart h pc
  have g := search sk (fun _ _ _ _ => pure .stop) e u xs call hu.regs.r2 hu.data.masks hu.len all hu.leaves
  refine SimRun.then_steps_var (M:=13) (SimRun.steps_then k g) ?_
  rintro v o c ⟨f,⟨pv,sp,fr,res,co,eq,fee⟩,_,rfl⟩ _
  obtain ⟨al,_,bound,_⟩ := m.feasible
  obtain ⟨z,ret,pz,r,e,sp2,regs⟩ := trX_spec m v pv sp al bound
  have saved : z.getReg .x1 = m.ret :=
    (regs (.x1,0) (by decide)).trans ((fr _ (by cases m <;> unfold fixedRange <;> decide)).trans hu.ret)
  rw [saved,show m.ret &&& ~~~1#64 = m.ret by cases m <;> decide] at pz
  refine ⟨13,13,z,le_rfl,ret,pz,preservesResult res (r _ (by decide)) e,?_,sp2,?_,?_⟩
  · intro eq
    refine ⟨?_,fun a ha => ⟨(co a ha).1.same e,(co a ha).2⟩⟩
    intro x hx
    refine (e x).trans ((fr x ?_).trans (hu.signed eq x hx))
    subst m
    unfold fixedRange
    change _ ∨ _ ∨ _ ∨ 16736144 ≤ x.toNat
    omega
  · exact (eh.trans eq).trans (fun q _ _ => e q)
  · unfold Cash at *
    simp only [ExecCost.add]
    omega


#print axioms done
end
end Alias29.Images.Tree.Retain
