import Alias29TreeBoth
import Uniform2752GuardAtAttempt

/-! Statement and proofs; built by the lead before landing.

`TopExit` (Uniform2752GuardAtAttempt) for the 2,754 image, and `SignEntry` at the true start state. The landed files are untouched; the three statements that lack a register fact are restated as primed copies.

**Where the facts are.** `Links.tree` (Alias29SignExec 27) already has `u.pc = 4136#64` in its postcondition: `Outcome` (Alias29TreeCommon 59) has `u.pc = m.ret` and `Mode.ret .sign = 4136`.
The stack pointer is not in `Outcome`. `trX_spec` (Alias29TreeStack 70), the exit of `ht_tree`, proves `t.getReg .x2 = BitVec.ofNat 64 (F + 112)` with `F = m.frame = m.sp - 112`, and `searchRun` (Alias29TreeSearch 49) discards it
(`obtain ⟨z, ret, pz, r, e, _, regs⟩`).

**What is proved here** (namespace `Alias29.Images.Tree`).
* `searchRun'`: `searchRun` with the conjunct `z.getReg .x2 = BitVec.ofNat 64 m.sp`, the same proof with the sixth component of `trX_spec` kept.
* `Outcome'` (= `Outcome` and `u.x2 = m.sp`), `full'` (`full`, Alias29TreeFull 24), `Shared'`, `shared'` (Alias29TreeFull 42), `sharedWithSearch'` (Alias29TreeBoth 33): the same statements with `Outcome'`.
* `links'`: `Tree.links` (Alias29TreeCommon 69) for `Shared'`, with `top := fun v u => ctx v u ∧ u.pc = 4136#64 ∧ u.getReg .x2 = BitVec.ofNat 64 Mode.sign.sp`. The `guard` hypothesis is stated with this `top`.
* `initial_sp`: `(initialState candidate .sign (sk, msg)).getReg .x2 = BitVec.ofNat 64 Mode.sign.sp` (the computation inside `signCall`, Alias29TreeCommon 44).
* `topExit_2754`: **`TopExit d s top'`** for `s := initialState candidate .sign (sk, msg)`, from `top'` itself and `initial_sp`. With `links'`, `guard_2754` and `entry_2754` (Uniform2752GuardAtAttempt) the `guard` field of `Links` for `P2754 seed` needs only `SignEntry seed s`.
* `signEntry_initial`: `SignEntry seed s` at `s := initialState candidate .sign (sk, msg)`, from the one named hypothesis `SeedAtStart`: `SkSeedInMem s seed` (the words at `0x10` and `0x18` are the seed). Proved: `x2 = 16736256`, `StackMS s 320`
  (`0xdd3000 + 320 ≤ 16736256 ≤ 2^24`, `16736256 % 8 = 0`), `x2 ≤ RO_MS = 0xffe7f0`, `x2 ≤ 16736256`, `0xfcfb00 + 528 ≤ x2`.

**The gap.** `SeedAtStart` is `SkSeedInMem s seed`. The start state has `Static.seed : At s 0 (bytes sk)` (`signStatic`, Alias29TreeStatic 34): the 32 bytes of the key at address 0. The seed is the second 16 bytes, so the words at `0x10` and `0x18`
are 16 bytes read by `getMem`; no lemma turns `At s 0 (bytes sk)` into `getMem` words, and nothing identifies `seed` with those bytes of `sk`. This is the only fact of `SignEntry` that is not proved.

**Boot keeps `x2`** (the remaining `sp` hypothesis of `dp_at_entry`, Uniform2752HotKeepsTables): `boot_x2 : (Hot.boot.res.toState s).getReg .x2 = s.getReg .x2` (`boot` is the 29-instruction preload at `initPC`, Alias29Trial 15, `symRun`).

**The first attempt is a `ReadyAt`.** It exists: `Startup.ready` (Alias29StartDispatch 38), `Loop.ReadyAt (stream s a) f (2^26) 26 0 (done s a)` from `Prepared s f`, with `Startup.ctrl` (Alias29StartDispatch 29: `x21 = 4992`, `Retry.Count (2^26) 26`,
`x18 = 0`, `pc = Hot.initPC` after `st70`), `Startup.startSalt` (the registers `x8`, `x9`, `x22`, `x23` after the hash response) and `salt_run` (Alias29StartSalt 53: from `pc = 4292`, 32 steps through the hash call to `done s a`).
`Startup.dispatch_run` (Alias29StartDispatch 74) takes `ready` as its `guard`-side premise; so no gap here.

**Joint satisfiability.** `top'` is implied by what `Outcome'` gives on every exit of the top-tree run; `Pass`, `top'` and `Loaded` hold together at an actual run, so `guard_2754` is not empty. `signEntry_initial` has the state `s` of the
submission, whose `x2` is `16736256`, so its sp facts are true, and `SeedAtStart` is a fact about the key written into memory by the harness's initial state. -/
set_option autoImplicit false
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
noncomputable section
set_option maxHeartbeats 250000
set_option maxRecDepth 4800

variable {A : Type} {d : Plan A} {m : Mode} {sk : SecretKey} {s t u : MachineState} {xs : List Value}
  {ctx : A → MachineState → Prop} {r : Routines} {find : List Value → OracleComp HashSpec (Option A)}

theorem searchRun' (sub : Search d ctx m find) (h : Inv m sk s t 412 xs) (legal : AllLegal xs) (pc : t.pc = pos m 70) :
    SimRun m.image t (find xs) (4+searchFuel+13) (fun z o c =>
      z.pc = m.ret ∧ z.getReg .x2 = BitVec.ofNat 64 m.sp ∧ Pk.KgResult z (project d o) ∧
      (m = .sign → keep s z ∧ ∀ a, o = some a → ctx a z) ∧ Cash c 101364 66095295) := by
  obtain ⟨u,k,call,hu⟩ := searchStart h pc
  have g := sub.call u xs call hu.regs.r2 hu.data.masks hu.len legal hu.leaves
  refine SimRun.then_steps_var (M:=13) (SimRun.steps_then k g) ?_
  rintro v o c ⟨f,⟨pv,sp,fr,res,co,fee⟩,_,rfl⟩ _
  obtain ⟨al,_,bound,_⟩ := m.feasible
  obtain ⟨z,ret,pz,r,e,hx,regs⟩ := trX_spec m v pv sp al bound
  have saved : z.getReg .x1 = m.ret :=
    (regs (.x1,0) (by decide)).trans ((fr _ (by cases m <;> unfold fixedRange <;> decide)).trans hu.ret)
  rw [saved,show m.ret &&& ~~~1#64 = m.ret by cases m <;> decide] at pz
  have hx2 : z.getReg .x2 = BitVec.ofNat 64 m.sp := by
    rw [hx]
    congr 1
    cases m <;> rfl
  refine ⟨13,13,z,le_rfl,ret,pz,hx2,preservesResult res (r _ (by decide)) e,?_,?_⟩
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

/-- `Outcome` with the stack pointer at the exit. -/
def Outcome' (d : Plan A) (ctx : A → MachineState → Prop) (m : Mode) (s u : MachineState) (v : Option A) (c : ExecCost) : Prop :=
  Outcome d ctx m s u v c ∧ u.getReg .x2 = BitVec.ofNat 64 m.sp

def Shared' (d : Plan A) (ctx : A → MachineState → Prop) (sk : SecretKey) : Prop :=
  ∀ m t, Entry m sk t → SimRun m.image t d.root topFuel (Outcome' d ctx m t)

theorem full' (p : Parts r m sk) (sub : Search d ctx m find) (e : Entry m sk s) :
    SimRun m.image s (r.compute find) topFuel (fun u x c => Tight c ∧ Outcome' d ctx m s u x c) := by
  obtain ⟨t,st,pc,init⟩ := start e
  have g := loopRun (old:=[]) p 412 init (by simp [AllLegal]) rfl pc (by unfold Warm;simp)
  unfold Routines.compute
  refine SimRun.splice (SimRun.steps_then st g) (by decide) ?_
  rintro v xs c ⟨b,⟨pv,hv,valid,price⟩,_,rfl⟩ hb
  have room : 20+bladeFuel 412 0+(4+searchFuel+13) ≤ topFuel := by decide
  refine (searchRun' sub hv valid pv).conseq (by omega) ?_
  rintro u o f ⟨ret,hx,res,sign,fee⟩ _
  have count := total price fee
  exact ⟨count,⟨count.budget,ret,res,sign⟩,hx⟩

theorem shared' (p : ∀ m, Parts r m sk) (sub : ∀ m, Search d ctx m find)
    (eq : d.root = r.compute find) : Shared' d ctx sk := by
  intro m t entry
  rw [eq]
  exact (full' (p m) (sub m) entry).conseq le_rfl fun _ _ _ h _ => h.2

open FieldTree in
theorem sharedWithSearch' {find : List Value → OracleComp HashSpec (Option A)} {sk : SecretKey}
    (sub : ∀ m, Search d ctx m find) (eq : d.root = (topOps sk fullNode).compute find) :
    Shared' d ctx sk :=
  shared' (concreteParts sk) sub eq

/-- The top of the plan after the top-tree run: the context, the return pc and the stack pointer. -/
def Top' (ctx : A → MachineState → Prop) (v : A) (u : MachineState) : Prop :=
  ctx v u ∧ u.pc = 4136#64 ∧ u.getReg .x2 = BitVec.ofNat 64 Mode.sign.sp

variable {msg : Message}

theorem links' (h : Shared' d ctx sk) (P : A → BitVec 256 → Loop.Guard)
    (attempts : ∀ v a, Loop.Implements (d.step v a) (stream (initialState candidate .sign (sk,msg)) a) (P v a))
    (guard : ∀ v u, Pass (initialState candidate .sign (sk,msg)) u (d.left v) (d.right v) →
      Top' ctx v u → ∀ t, Loaded (st10 u) t (d.left v) (d.right v) → ∀ a, P v a (done t a)) :
    Links d (initialState candidate .sign (sk,msg)) (Top' ctx) P := by
  refine ⟨?_,attempts,guard⟩
  intro t tc
  refine (h .sign t (signCall tc)).conseq le_rfl ?_
  rintro u v c ⟨⟨b,pc,res,f⟩,hx⟩ _
  refine ⟨b,pc,?_⟩
  cases v with
  | none => exact res
  | some x =>
    change u.getReg .x10 = 1#64 ∧ Pk.NodeAt u _ (d.left x) ∧ Pk.NodeAt u _ (d.right x) at res
    obtain ⟨eq,l,r⟩ := res
    obtain ⟨fr,g⟩ := f rfl
    exact ⟨⟨fun a ha => (fr a ha).trans (congrFun tc.mem a),
      ⟨l.1,l.2.1,r.1,r.2.1⟩,by rw [eq];decide⟩,⟨g x rfl, pc, hx⟩⟩

theorem initial_sp (sk : SecretKey) (msg : Message) :
    (initialState candidate .sign (sk,msg)).getReg .x2 = BitVec.ofNat 64 Mode.sign.sp := by
  have db : dataBase (candidate.image .sign) = 16736256 := Sign.facts.2
  unfold initialState
  simp only [db]
  rfl

/-- **`TopExit`** for the top of `links'`. -/
theorem topExit_2754 (sk : SecretKey) (msg : Message) :
    Alias29.Images.Ring.TopExit d (initialState candidate .sign (sk,msg)) (Top' ctx) := by
  intro v u _ ht
  obtain ⟨_, hpc, hsp⟩ := ht
  exact ⟨hpc, hsp.trans (initial_sp sk msg).symm⟩

end
end Alias29.Images.Tree

namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-- The preload block keeps the stack pointer. -/
theorem boot_x2 (s : MachineState) : (boot.res.toState s).getReg .x2 = s.getReg .x2 := by
  first
  | rfl
  | simp [SymState.toState_getReg, boot.res, RegFile.get]

end Alias29.Images.Hot

namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
noncomputable section

/-- **The one missing fact of `SignEntry`**: the words at `0x10` and `0x18` of the start state are the seed. -/
def SeedAtStart (sk : SecretKey) (msg : Message) (seed : BitVec 128) : Prop :=
  FieldTree.SkSeedInMem (initialState candidate .sign (sk,msg)) seed

/-- **`SignEntry`** at the start state of the submission, from `SeedAtStart`. -/
theorem signEntry_initial (sk : SecretKey) (msg : Message) (seed : BitVec 128) (hs : SeedAtStart sk msg seed) :
    Alias29.Images.Ring.SignEntry seed (initialState candidate .sign (sk,msg)) := by
  have n : ((initialState candidate .sign (sk,msg)).getReg .x2).toNat = 16736256 := by
    rw [initial_sp]
    rfl
  have hst : FieldTree.Sr.StackMS (initialState candidate .sign (sk,msg)) 320 := by
    unfold FieldTree.Sr.StackMS
    rw [n]
    decide
  have hro : ((initialState candidate .sign (sk,msg)).getReg .x2).toNat ≤ Alias29.Images.FieldTree.Pre.RO_MS := by
    rw [n]
    decide
  refine ⟨Alias29.Images.Ring.inputs_of_parts hs hst hro, ?_, ?_⟩ <;> rw [n] <;> decide

#print axioms searchRun'
#print axioms full'
#print axioms links'
#print axioms topExit_2754
#print axioms initial_sp
#print axioms signEntry_initial
#print axioms Alias29.Images.Hot.boot_x2

end
end Alias29.Images.Tree
