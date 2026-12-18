import Alias29StartSalt
namespace Alias29.Images.Startup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795
set_option maxHeartbeats 160000
set_option maxRecDepth 10000

structure Prepared (s : MachineState) (f : Hot.Filter) : Prop where
  data : At s 16736256 signData
  hi : s.getMem 4992 = BitVec.ofNat 64 f.hi.val
  lo : s.getMem 5000 = BitVec.ofNat 64 f.lo.val
  top : ∀ r, f.disabled r = (Hot.forbidden s 393216 (BitVec.ofNat 64 r.val) != 0)
  pair : ∀ r y, f.filled r y = (Hot.forbidden s 397312 (BitVec.ofNat 64 (512*r.val+y.val)) != 0)

theorem startWord (u : MachineState) (h : u.getReg .x12 = 4160#64) :
    (st70 u).getReg .x8 = u.getMem 4160 ∧
    (st70 u).getReg .x9 = ((u.getMem 4168 <<< (36 : Nat)) >>> (36 : Nat)) ∧
    (st70 u).getReg .x22 = u.getMem 4992 ∧
    (st70 u).getReg .x23 = u.getMem 5000 := by
  simp only [st70,Result.toState_getReg,b70.res,RegFile.get,E.eval,BinOp.eval,h]
  exact ⟨rfl,rfl,rfl,rfl⟩
theorem startSalt (s : MachineState) (a : BitVec 256) :
    (done s a).getReg .x8 = a.extractLsb' 0 64 ∧
    (done s a).getReg .x9 = ((a.extractLsb' 64 64 <<< (36 : Nat)) >>> (36 : Nat)) ∧
    (done s a).getReg .x22 = (done s a).getMem 4992 ∧
    (done s a).getReg .x23 = (done s a).getMem 5000 := by
  exact startWord (writeHash (st49 s) a) rfl

theorem ctrl : ∀ u : MachineState, (st70 u).getReg .x21 = 4992#64 ∧ Retry.Count (st70 u) (2^26) 26 ∧ (st70 u).getReg .x18 = 0#64 ∧ (st70 u).pc = Hot.initPC := by
  intro u
  have h : (st70 u).getReg .x18 = 0#64 := rfl
  have k : (st70 u).getReg .x19 = 67108864#64 := rfl
  have j : (st70 u).getReg .x20 = 0#64 := rfl
  refine ⟨rfl,?_,h,rfl⟩
  unfold Retry.Count
  rw [h,k,j]
  decide

theorem ready {s : MachineState} {f : Hot.Filter} (h : Prepared s f) (a : BitVec 256) :
    Loop.ReadyAt (stream s a) f (2^26) 26 0 (done s a) := by
  have high : Caller.High s (done s a) 4192 := fun x hx => outside s a x (.inr hx)
  have low : Hot.Low s (done s a) := fun x hx => outside s a x (.inl (by omega))
  have z1 : (done s a).getReg .x21 = 4992#64 ∧ Retry.Count (done s a) (2^26) 26 ∧ (done s a).getReg .x18 = 0#64 ∧ (done s a).pc = Hot.initPC := ctrl (writeHash (st49 s) a)
  obtain ⟨l,r,x,y⟩ := startSalt s a
  generalize done s a = t at *
  obtain ⟨z2,z3,z4,z5⟩ := z1
  refine ⟨⟨⟨?_,?_,?_,?_⟩,high.keep h.data (by decide) (by rw [signLength];decide),
    ?_,z2,z3,z4⟩,z5,by decide,by decide⟩
  · rw [y]
    exact (high _ (by decide)).trans h.lo
  · rw [x]
    exact (high _ (by decide)).trans h.hi
  · intro r
    rw [h.top]
    unfold Hot.forbidden
    rw [high _ (Hot.maskHigh _ _ (by decide) (by decide))]
  · intro r y
    rw [h.pair]
    unfold Hot.forbidden
    rw [high _ (Hot.maskHigh _ _ (by decide) (by decide))]
  · unfold Hot.stream stream
    rw [l,r,low _ (by decide), low _ (by decide), low _ (by decide), low _ (by decide)]

noncomputable section
open Loop
def dispatch (s : MachineState) (f : Hot.Filter) (step : BitVec 256 → Body) :=
  Scheme.hQuery (salt s) >>= fun a => program (step a) (stream s a) 26 f (2^26) 0

def charge (t : MachineState) (o : Option Sig) (c : ExecCost) :=
  Done t o ∧ c.blocks ≤ 1+2^26+26*7431667 ∧ c.calls ≤ c.blocks ∧
  c.cycles ≤ 130*c.blocks + 31 + 118*2^26 + 26*992066495

theorem dispatch_run {s : MachineState} {f : Hot.Filter} {step : BitVec 256 → Body}
    {P : BitVec 256 → Guard} (hp : s.pc = 4292#64) (prep : Prepared s f)
    (impl : ∀ a, Implements (step a) (stream s a) (P a)) (guard : ∀ a, P a (done s a)) :
    SimRun Sign.image s (dispatch s f step) (32+fuel (2^26) 26) charge := by
  unfold dispatch
  refine SimRun.splice (salt_run s hp) (by omega) ?_
  rintro t a c ⟨rfl,hs,hc,hb,hq⟩ _
  refine (Loop.run (impl a) 26 f _ _ _ (ready prep a) (guard a)).conseq (by omega) ?_
  rintro z o d ⟨g,b⟩ _
  refine ⟨g,?_⟩
  unfold Budget at b
  simp only [ExecCost.add]
  omega

#print axioms dispatch_run
end
end Alias29.Images.Startup
