import Alias29StartEntry
namespace Alias29.Images.Startup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 115000

structure Valid (s : MachineState) : Prop where
  pc : s.pc = 4096#64
  data : At s 16736256 signData
  dp : blank s
  cache : clear s

theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]; rfl

theorem pcBuffers (s : MachineState) (buf : List (Nat × List Byte)) :
    (buf.foldl (fun st p => st.writeBytesAsWords (BitVec.ofNat 64 p.1) p.2) s).pc = s.pc := by
  induction buf generalizing s with
  | nil => rfl
  | cons p l ih => rw [List.foldl_cons,ih,pc_writeBytesAsWords]

theorem pcInitial (sub : Submission) (p : Program) (i : ShrincsGolf.Input sub.sizes p) :
    (initialState sub p i).pc = 4096#64 := by
  unfold initialState
  simp only [MachineState.pc_setReg,pcBuffers,pc_writeBytesAsWords]
  rfl

theorem valid (sk : SecretKey) (msg : Message) : Valid (initialState candidate .sign (sk,msg)) :=
  ⟨pcInitial candidate .sign (sk,msg),initialSign sk msg,fun a ha hb => zeroRange sk msg a (by omega) (by omega),
    fun a ha hb => zeroRange sk msg a (by omega) (by omega)⟩

def keep (s u : MachineState) :=
  ∀ a : Word, (a.toNat < 80 ∨ (65536 ≤ a.toNat ∧ a.toNat < 262144) ∨
    (393216 ≤ a.toNat ∧ a.toNat < 423680) ∨ 16736256-8 ≤ a.toNat) → u.getMem a = s.getMem a

structure Pass (s u : MachineState) (x y : Node) : Prop where
  keepMem : keep s u
  top : pairAt u x y
  nonzero : u.getReg .x10 ≠ 0#64

theorem sameInputs {s u t : MachineState} (h : keep s u) (f : same u t) :
    salt t = salt s ∧ stream t = stream s := by
  rw [f.salt_eq]
  refine ⟨?_,?_⟩
  · unfold salt
    rw [h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide)]
  · funext a
    rw [f.stream_eq]
    unfold stream
    rw [h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide)]

def afterFuel := 43349+32+Loop.fuel (2^26) 26
def afterCost (t : MachineState) (o : Option Loop.Sig) (c : ExecCost) :=
  Loop.Done t o ∧ c.blocks ≤ 1+2^26+26*7431667 ∧ c.calls ≤ c.blocks ∧
  c.cycles ≤ 130*c.blocks + 43404 + 118*2^26 + 26*992066495

theorem go {s u : MachineState} {x y : Node} {step : BitVec 256 → Loop.Body}
    {P : BitVec 256 → Loop.Guard}
    (ini : Valid s) (hp : u.pc = 4136#64) (pass : Pass s u x y)
    (imp : ∀ a, Loop.Implements (step a) (stream s a) (P a))
    (g : ∀ t, Loaded (st10 u) t x y → ∀ a, P a (done t a)) :
    SimRun Sign.image u (dispatch s (fresh x y) step) afterFuel afterCost := by
  obtain ⟨st,pc,mem,_⟩ := branch u hp
  rw [if_neg pass.nonzero] at pc
  have eq : keep s (st10 u) := fun a ha => (congrFun mem a).trans (pass.keepMem a ha)
  have high : Caller.High s (st10 u) (16736256-8) := fun a ha => eq a (.inr (.inr (.inr ha)))
  have data := high.keep ini.data (by decide) (by rw [signLength];decide)
  have hz : blank (st10 u) := fun a ha hb => (eq a (by omega)).trans (ini.dp a ha hb)
  have cl : clear (st10 u) := fun a ha hb => (eq a (by omega)).trans (ini.cache a ha hb)
  have nodes : pairAt (st10 u) x y := pass.top
  obtain ⟨t,k,c,hk,hc,b,lt⟩ := setup pc data hz cl nodes
  obtain ⟨h1,h2⟩ := sameInputs eq lt.frame
  rw [← h2] at imp
  have post := dispatch_run lt.pc lt.selected imp (g t lt)
  unfold dispatch at post ⊢
  rw [h1,h2] at post
  refine (SimRun.steps_then (st.trans b) post).conseq (by unfold afterFuel;omega) ?_
  rintro v o d ⟨e,⟨ok,bl,calls,cy⟩,_,rfl⟩ _
  refine ⟨ok,?_,?_,?_⟩ <;> simp only [ExecCost.add] <;> omega

theorem stop {u : MachineState} (hp : u.pc = 4136#64) (zero : u.getReg .x10 = 0#64) :
    SimRun Sign.image u (pure none) afterFuel afterCost := by
  obtain ⟨st,pc,_,_⟩ := branch u hp
  rw [if_pos zero] at pc
  have b := st.trans (Retry.run277 _ pc True.intro)
  refine (SimRun.of_steps_val none b).conseq (by unfold afterFuel;omega) ?_
  rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
  exact ⟨⟨Retry.call277 _,rfl,rfl⟩,by decide,by decide,by decide⟩

#print axioms go
#print axioms stop
end
end Alias29.Images.Startup
