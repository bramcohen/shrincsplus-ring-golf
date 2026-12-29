import SignLogRingCalls2752

/-! Bound the path and guard tests at each link, using the symbolic
blocks from SignRingChain2752. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.LogCharge
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge window)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {s t : MachineState}

private theorem path (hp : s.pc = pc 193) (slot : Room (s.getReg .x30)) :
    ∃ t k, Steps image s k k t ∧ k ≤ 4 ∧ t.pc = pc 197 ∧ Hold s t ∧
      t.getReg .x4 = s.getReg .x4 ∧ t.getReg .x28 = s.getReg .x28 := by
  have a := symRun_sound cmpPath (here 193 1 (by decide)) s hp True.intro
  let u := cmpPath.res.toState s
  have p : u.pc = if !(s.getReg .x28 == s.getReg .x29) then pc 197 else pc 194 := rfl
  split at p
  · exact ⟨_,_,a,by decide,p,⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩,rfl,rfl⟩
  · have room : Room (u.getReg .x30) := slot
    have d := symRun_sound putPath (here 194 3 (by decide)) u p (by
      simp only [Result.obligs,putPath.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
      repeat' first | apply And.intro | exact room.valid _ (by decide) (by decide))
    refine ⟨_,_,a.trans d,by decide,rfl,⟨?_,?_⟩,rfl,rfl⟩
    · intro r _; cases r <;> rfl
    · intro z hz
      change (putPath.res.toState u).getMem z = u.getMem z
      apply memEval_frame
      simp only [putPath.res,List.mem_cons,List.not_mem_nil,or_false]
      rintro x (rfl|rfl|rfl) <;> rintro rfl <;>
        simp only [Addr.eval,E.eval] at hz <;> exact room.excluded _ (by decide) hz

private theorem guard (hp : s.pc = pc 197) :
    ∃ t k, Steps image s k k t ∧ k ≤ 5 ∧ t.pc = pc 202 ∧ Hold s t ∧
      t.getReg .x4 = s.getReg .x4 ∧ t.getReg .x28 = s.getReg .x28 := by
  have a := symRun_sound cmpGuard (here 197 1 (by decide)) s hp True.intro
  let u := cmpGuard.res.toState s
  have p : u.pc = if !(s.getReg .x28 == s.getReg .x31) then pc 202 else pc 198 := rfl
  split at p
  · exact ⟨_,_,a,by decide,p,⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩,rfl,rfl⟩
  · have d := symRun_sound putGuard (here 198 4 (by decide)) u p True.intro
    refine ⟨_,_,a.trans d,by decide,rfl,⟨?_,?_⟩,rfl,rfl⟩
    · intro r hr; cases r <;> first | exact absurd hr (by decide) | rfl
    · intro z hz
      change (putGuard.res.toState u).getMem z = u.getMem z
      apply memEval_frame
      simp only [putGuard.res,List.mem_cons,List.not_mem_nil,or_false]
      rintro x (rfl|rfl|rfl) <;> rintro rfl <;>
        simp only [Addr.eval] at hz <;> exact absurd hz (by decide)

theorem chain (h : Hash) (hp : s.pc = pc 193) (p : Port s) (slot : Room (s.getReg .x30))
    {base n : Nat} (fit : base + 256*n < 2^64)
    (x : s.getReg .x4 = w base) (y : s.getReg .x28 = w (base + 256*n)) :
    ∃ t, Charge h s t n (10+37*n) ∧ t.pc = pc 203 ∧ Hold s t := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    obtain ⟨u,i,a,li,pu,au,xu,yu⟩ := path hp slot
    obtain ⟨v,j,d,lj,pv,av,xv,yv⟩ := guard pu
    have e := symRun_sound cmpLoop (here 202 1 (by decide)) v pv True.intro
    let z := cmpLoop.res.toState v
    have hold : Hold s z := (au.trans av).trans ⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩
    have run : Charge h s z 0 10 := by
      have endStep : Steps image v 1 1 z := e
      exact (Charge.steps h ((a.trans d).trans endStep) (by rw [hp]; decide)
        (by rw [hp]; decide) (by omega)).weaken (by omega)
    have zx : z.getReg .x4 = w base := xv.trans (xu.trans x)
    have zy : z.getReg .x28 = w (base + 256*n) := yv.trans (yu.trans y)
    have next : z.pc = if 0 < n then pc 168 else pc 203 := by
      change (if (z.getReg .x4).ult (z.getReg .x28) then pc 168 else pc 203) = _
      rw [zx,zy,BitVec.ult,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt fit]
      simp only [decide_eq_true_eq]
      split <;> split <;> first | rfl | omega
    cases n with
    | zero => exact ⟨_,run,next.trans (if_neg (by decide)),hold⟩
    | succ n =>
      obtain ⟨r,b,ar⟩ := link_call (next.trans (if_pos (by omega))) (hold.port p) h
      have hr := hold.trans ar.toHold
      have yr : r.getReg .x28 = w (base + 256*n) := by
        rw [ar.tag,zy]
        change w _ - w 256 = _
        rw [w,w,bv_ofNat_sub (by omega) fit]
        congr 1
      have room : Room (r.getReg .x30) := by rw [hr.reg _ (by decide)]; exact slot
      obtain ⟨t,c,pt,ht⟩ := ih n (by omega) ar.next (hr.port p) room (by omega)
        (ar.base.trans zx) yr
      have path := (run.trans b).trans c
      rw [show 0+1+n = n+1 by omega] at path
      exact ⟨_,path.weaken (by omega),pt,hr.trans ht⟩

#print axioms path
#print axioms guard
#print axioms chain
end Alias29.U2752.Signer.Scan.RingRows.LogCharge
