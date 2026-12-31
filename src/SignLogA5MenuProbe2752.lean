import SignLogA5ColdMenu2752

/-! Exact owner menu paths ending at calls or the last branch of a slice.
See SignLogA5MenuProbe2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Probe
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Cached
open Uniform2752.Digest (Place)
open Alias29.U2752.LogCap.OwnerPass (ownerRegion)
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3000000

variable {s t u v : MachineState} {p : Word} {f a n i : ℕ} {g : Args}

private def introBlock (p : Word) : Walk.Blocks := [(p,Signer.OwnerTip.code.take 7)]

private theorem introRun (e : Signer.OwnerMenu.Entry s p f a n) :
    ∃ t, Steps image s 7 7 t ∧ Signer.OwnerTip.Calling s t p f a n := by
  obtain ⟨t,run,call⟩ := Signer.OwnerTip.prepare e.site.code_at e.pc e.toReady
  have site := e.site
  have old : Walk.Placed Signer.image (introBlock p) := by
    rcases site with rfl|rfl|rfl <;> refine ⟨?_,trivial⟩ <;>
      exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have new : Walk.Placed image (introBlock p) := by
    rcases site with rfl|rfl|rfl <;> refine ⟨?_,trivial⟩ <;>
      exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have ok : Walk.ownerCheck (introBlock p) 7 s.pc := by
    rw [e.pc]
    rcases site with rfl|rfl|rfl <;> decide +kernel
  exact ⟨t,Walk.ownerSteps old new ok run le_rfl,call⟩

private def blocks : Walk.Blocks :=
  [(0x6da8,enterCode ++ sideCode),(0x6f50,nextCode)]

private theorem oldCode : Walk.Placed Signer.image blocks :=
  ⟨first_at,next_at,trivial⟩

private theorem newCode : Walk.Placed image blocks := by
  refine ⟨?_,?_,trivial⟩ <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

def Spill (s t : MachineState) : Prop :=
  ∀ q : Word, q.toNat < 0x1928 ∨ 0x1980 ≤ q.toNat → t.getMem q = s.getMem q

structure Setup (s t : MachineState) (p : Word) (f a n : ℕ) : Prop where
  pc : t.pc = 0x6e00
  side : Side (Signer.OwnerMenu.args s f a n) 0 t
  spill : Spill s t
  regs : WalkRegs s t
  prior : ∃ w, Signer.OwnerTip.Calling s w p f a n ∧ saved t = Stores.Cached.regs w

theorem setup (e : Signer.OwnerMenu.Entry s p f a n) :
    ∃ t, Steps image s 29 29 t ∧ Setup s t p f a n := by
  obtain ⟨w,first,c⟩ := introRun e
  have arg : args w = Signer.OwnerMenu.args s f a n := by
    rw [args,c.dst,c.owner,c.offset]
    rfl
  have ports : Ports w := ⟨(c.keep _ (by decide)).trans e.ports.state,
    (c.keep _ (by decide)).trans e.ports.mode,(c.keep _ (by decide)).trans e.ports.src,
    (c.keep _ (by decide)).trans e.ports.len,(c.keep _ (by decide)).trans e.ports.dst⟩
  obtain ⟨t,run,pc,side,save,frame,reg⟩ := prepare_walk c.pc ports
  have ok : Walk.ownerCheck blocks 22 w.pc := by rw [c.pc]; decide +kernel
  have steps := Walk.ownerSteps oldCode newCode ok run le_rfl
  rw [arg] at side
  exact ⟨t,first.trans steps,pc,side,fun q hq => (frame q hq).trans (congrFun c.mem q),
    reg.trans ⟨c.keep _ (by decide),c.keep _ (by decide)⟩,w,c,save⟩

def target (g : Args) (s : MachineState) (i : ℕ) : Word :=
  if s.getMem (ptr g s i + 56) = 0 then 0x6e30 else 0x6f50

structure Tested (g : Args) (i : ℕ) (s t : MachineState) : Prop where
  pc : t.pc = target g s i
  side : Side g i t
  write : Write g i s t
  half : t.getReg .x31 = ptr g s i
  index : t.getReg .x8 = (s.getByte (g.table i)).zeroExtend 64
  regs : WalkRegs s t

theorem test (pc : s.pc = 0x6e00) (valid : Valid g) (side : Side g i s) (hi : i < 2) :
    ∃ t, Steps image s 12 15 t ∧ Tested g i s t := by
  obtain ⟨t,run,next,c,write,half,key,reg⟩ := side_walk pc valid side hi
  have ok : Walk.ownerCheck blocks 12 s.pc := by rw [pc]; decide +kernel
  exact ⟨t,Walk.ownerSteps oldCode newCode ok run le_rfl,next,c,write,half,key,reg⟩

theorem advanceSide (pc : s.pc = 0x6f50) (side : Side g i s) (hi : i < 2) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = (if i = 0 then 0x6e00 else 0x6f60) ∧
      Side g (i+1) t ∧ t.mem = s.mem ∧ WalkRegs s t := by
  obtain ⟨t,run,next,c,mem,reg⟩ := next_walk pc side hi
  have ok : Walk.ownerCheck blocks 4 s.pc := by rw [pc]; decide +kernel
  exact ⟨t,Walk.ownerSteps oldCode newCode ok run le_rfl,next,c,mem,reg⟩

theorem Tested.heap (a : Tested g i s t) (valid : Valid g) (hi : i < 2) : HeapOnly s t := by
  intro q hq
  apply a.write.other valid hi
  rintro rfl
  rw [valid.dest_add _ (by decide),show (16 : Word).toNat = 16 from rfl] at hq
  have := valid.lo
  have := valid.hi
  omega

theorem Spill.stable (f : Spill s t) : StableWords s t :=
  ⟨fun q hq => f q (by unfold ownerRegion at hq; omega),f _ (by decide),
    f _ (by decide),f _ (by decide)⟩

theorem Spill.selector (f : Spill s t) (valid : Valid g) (hi : i < 2) :
    t.getByte (g.table i) = s.getByte (g.table i) ∧ ptr g t i = ptr g s i :=
  commonHalf (s := s) (t := t) (fun q hq => f q (.inr (by omega))) valid hi

theorem Spill.target_eq (f : Spill s t) (valid : Valid g) (hi : i < 2) :
    target g t i = target g s i := by
  have half := valid.half hi s
  rw [target,target,(f.selector valid hi).2,f _ (.inr ?_)]
  rw [half.add _ (by decide)]
  have := half.lo
  omega

theorem measured {n c : ℕ} (h : Hash) (p : Place)
    (l : StableWords s u) (r : StableWords t v)
    (left : Steps image s n c u) (right : Steps image t n c v)
    (out : ¬ Direct.inside Issue.OwnerExit.windows u.pc) (same : v.pc = u.pc) :
    OwnerWalk h p s t u v n := by
  have dry := drySteps (Issue.OwnerExit.stopped h right (by rw [same]; exact out)) right
  have first := drySteps (Issue.OwnerExit.stopped h left out) left
  exact ⟨l,r,⟨n,⟨first.1,[],first.2,by simp⟩,le_rfl⟩,n,⟨dry.1,[],dry.2,by simp⟩,le_rfl⟩

#print axioms setup
#print axioms test
#print axioms advanceSide
#print axioms Tested.heap
#print axioms Spill.stable
#print axioms Spill.selector
#print axioms Spill.target_eq
#print axioms measured
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Probe
