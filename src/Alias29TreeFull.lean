import Alias29TreeRound
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
noncomputable section
set_option maxHeartbeats 135000
set_option maxRecDepth 3700
section
section
def Routines.loop (d : Routines) : Nat → Nat → List Nat → List Value → OracleComp HashSpec (List Value)
  | 0,_,_,xs => pure xs
  | k+1,i,co,xs => d.prepare i co >>= fun a => d.node i a >>= fun v => d.loop k (i+1) a (xs++[v])

def groups (i : Nat) := 35 - (i+11)/12
def bladeFuel (k i : Nat) := k*60543+groups i*210022
def paid (k i : Nat) (c : ExecCost) := Cash c (k*927+groups i*13) (k*74443+groups i*210022)
theorem advance {i : Nat} (hi : i < 412) : groups i = groups (i+1)+refresh i := by
  unfold groups refresh
  split <;> omega

theorem sumFee {i : Nat} (hi : i < 412) {a b c : ExecCost} {k : Nat}
    (h : Cash a (13*refresh i) (prepFuel i)) (g : Cash b 927 74437) (r : paid k (i+1) c) :
    paid (k+1) i (a.add (b.add c)) := by
  unfold paid at *
  rw [advance hi]
  unfold Cash at *
  unfold prepFuel at h
  simp only [ExecCost.add]
  omega

variable {d : Routines} {m : Mode} {sk : SecretKey} {s t : MachineState} {i : Nat} {xs : List Value}
    {old : List Nat}

theorem loopRun (p : Parts d m sk) (k : Nat) (h : Inv m sk s t i xs)
    (all : AllLegal xs) (eq : i+k = 412) (pc : t.pc = nextPC m i) (w : Warm d t i old) :
    SimRun m.image t (d.loop k i old xs) (bladeFuel k i) (fun u ys c =>
      u.pc = pos m 70 ∧ Inv m sk s u 412 ys ∧ AllLegal ys ∧ paid k i c) := by
  induction k generalizing i t old xs with
  | zero =>
    have e : i=412 := by omega
    subst i
    rw [Routines.loop]
    refine (SimRun.of_steps_val xs (Steps.refl t)).conseq (Nat.zero_le _) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨pc,h,all,by unfold paid Cash;decide⟩
  | succ k ih =>
    have hi : i < 412 := by omega
    rw [nextPC,if_pos hi] at pc
    rw [Routines.loop]
    have f : bladeFuel (k+1) i = prepFuel i + 60537 + bladeFuel k (i+1) := by
      unfold bladeFuel prepFuel
      rw [advance hi]
      omega
    refine SimRun.splice (prepRound p h hi pc w) (by omega) ?_
    rintro u co a ⟨pcu,hu,x,tape,fee⟩ ha
    refine SimRun.splice (oneLeaf p hu hi pcu x tape) (by omega) ?_
    rintro v val b ⟨pcv,hv,wv,legal,fee'⟩ hb
    have seen : AllLegal (xs++[val]) := by
      intro y hy
      rcases List.mem_append.mp hy with h|h
      · exact all y h
      · rw [List.mem_singleton] at h;exact h.symm ▸ legal
    refine (ih hv seen (by omega) pcv wv).conseq (by omega) ?_
    rintro z ys c ⟨pcz,hz,ok,cy⟩ _
    exact ⟨pcz,hz,ok,sumFee hi fee fee' cy⟩
#print axioms loopRun
end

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

variable {A : Type} {d : Plan A} {m : Mode} {sk : SecretKey} {s : MachineState}
  {ctx : A → MachineState → Prop} {r : Routines} {find : List Value → OracleComp HashSpec (Option A)}

def Routines.compute (r : Routines) (f : List Value → OracleComp HashSpec (Option A)) :=
  r.loop 412 0 [] [] >>= f

def Tight (c : ExecCost) := Cash c 483743 104116601
theorem total {b c : ExecCost} (x : paid 412 0 b) (y : Cash c 101364 66095295) :
    Tight (((ExecCost.mk 20 20 0 0).add b).add c) := by
  unfold paid groups at x
  unfold Tight
  unfold Cash at *
  simp only [ExecCost.add]
  omega
theorem Tight.budget {c : ExecCost} (h : Tight c) : topBudget c := by
  unfold Tight Cash at h
  unfold topBudget
  omega

theorem full (p : Parts r m sk) (sub : Search d ctx m find) (e : Entry m sk s) :
    SimRun m.image s (r.compute find) topFuel (fun u x c => Tight c ∧ Outcome d ctx m s u x c) := by
  obtain ⟨t,st,pc,init⟩ := start e
  have g := loopRun (old:=[]) p 412 init (by simp [AllLegal]) rfl pc (by unfold Warm;simp)
  unfold Routines.compute
  refine SimRun.splice (SimRun.steps_then st g) (by decide) ?_
  rintro v xs c ⟨b,⟨pv,hv,valid,price⟩,_,rfl⟩ hb
  have room : 20+bladeFuel 412 0+(4+searchFuel+13) ≤ topFuel := by decide
  refine (searchRun sub hv valid pv).conseq (by omega) ?_
  rintro u o f ⟨ret,res,sign,fee⟩ _
  have count := total price fee
  exact ⟨count,count.budget,ret,res,sign⟩

theorem shared (p : ∀ m, Parts r m sk) (sub : ∀ m, Search d ctx m find)
    (eq : d.root = r.compute find) : Shared d ctx sk := by
  intro m t entry
  rw [eq]
  exact (full (p m) (sub m) entry).conseq le_rfl fun _ _ _ h _ => h.2

#print axioms shared
end
end Alias29.Images.Tree
