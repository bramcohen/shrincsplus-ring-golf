import SignRingHash2752

/-! Save selected outputs before testing whether another unary call
is due. Each unary call reduces the serial tag by 256. -/
namespace Alias29.U2752.Signer.Scan.RingRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1100000

variable {s t : MachineState}

abbrev cmpPath.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (.reg .x28) (.reg .x29) (.c 0x6ca4#64) (.c 0x6c98#64)), .branch, 1, 1⟩
theorem cmpPath : (symRun {} (part 193 1) (pc 193) 1) = some cmpPath.res := by rfl
abbrev putPath.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [(⟨(some (.reg .x30)), 16#64⟩, (.reg .x15)), (⟨(some (.reg .x30)), 8#64⟩, (.reg .x14)), (⟨(some (.reg .x30)), 0#64⟩, (.reg .x13))], [.valid ⟨(some (.reg .x30)), 16#64⟩ 8, .valid ⟨(some (.reg .x30)), 8#64⟩ 8, .valid ⟨(some (.reg .x30)), 0#64⟩ 8]⟩, (.c 0x6ca4#64), .fuel, 3, 3⟩
theorem putPath : (symRun {} (part 194 3) (pc 194) 3) = some putPath.res := by rfl
abbrev cmpGuard.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (.reg .x28) (.reg .x31) (.c 0x6cb8#64) (.c 0x6ca8#64)), .branch, 1, 1⟩
theorem cmpGuard : (symRun {} (part 197 1) (pc 197) 1) = some cmpGuard.res := by rfl
abbrev putGuard.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.c 0x2000#64) }, [(⟨none, 0x2010#64⟩, (.reg .x15)), (⟨none, 0x2008#64⟩, (.reg .x14)), (⟨none, 0x2000#64⟩, (.reg .x13))], []⟩, (.c 0x6cb8#64), .fuel, 4, 4⟩
theorem putGuard : (symRun {} (part 198 4) (pc 198) 4) = some putGuard.res := by rfl
abbrev cmpLoop.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ltu (.reg .x4) (.reg .x28) (.c 0x6c30#64) (.c 0x6cbc#64)), .branch, 1, 1⟩
theorem cmpLoop : (symRun {} (part 202 1) (pc 202) 1) = some cmpLoop.res := by rfl

/-- Room for the three 64-bit limbs, in the path area or either row. -/
def Room (a : Word) := a.toNat % 8 = 0 ∧
  (8192 ≤ a.toNat ∧ a.toNat+24 ≤ 9696 ∨ 0xa8000 ≤ a.toNat ∧ a.toNat+24 ≤ 0xc8040)

theorem Room.valid {a : Word} (ok : Room a) (off : Word)
    (al : off.toNat % 8 = 0) (sm : off.toNat ≤ 16) : accessValid (a+off) 8 = true := by
  unfold Room at ok
  apply accessValid_of_nat <;> rw [BitVec.toNat_add] <;> first | omega | unfold MEMORY_BYTES; omega

theorem Room.excluded {a : Word} (ok : Room a) (off : Word) (sm : off.toNat ≤ 16) :
    ¬ Safe (a+off) := by
  unfold Room at ok
  intro good
  have h : (a+off).toNat = a.toNat + off.toNat := by rw [BitVec.toNat_add]; omega
  have h' : 8192 ≤ (a+off).toNat := by omega
  rcases good with g|g|g|g|g|g <;> first | omega | rw [g] at h'; exact absurd h' (by decide)

private theorem path (hp : s.pc = pc 193) (slot : Room (s.getReg .x30)) :
    ∃ t k, Steps image s k k t ∧ t.pc = pc 197 ∧ Hold s t ∧
      t.getReg .x4 = s.getReg .x4 ∧ t.getReg .x28 = s.getReg .x28 := by
  have a := symRun_sound cmpPath (here 193 1 (by decide)) s hp True.intro
  let u := cmpPath.res.toState s
  have p : u.pc = if !(s.getReg .x28 == s.getReg .x29) then pc 197 else pc 194 := rfl
  split at p
  · exact ⟨_,_,a,p,⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩,rfl,rfl⟩
  · have room : Room (u.getReg .x30) := slot
    have d := symRun_sound putPath (here 194 3 (by decide)) u p (by
      simp only [Result.obligs,putPath.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
      repeat' first | apply And.intro | exact room.valid _ (by decide) (by decide))
    refine ⟨_,_,a.trans d,rfl,⟨?_,?_⟩,rfl,rfl⟩
    · intro r _; cases r <;> rfl
    · intro z hz
      change (putPath.res.toState u).getMem z = u.getMem z
      apply memEval_frame
      simp only [putPath.res,List.mem_cons,List.not_mem_nil,or_false]
      rintro x (rfl|rfl|rfl) <;> rintro rfl <;>
        simp only [Addr.eval,E.eval] at hz <;> exact room.excluded _ (by decide) hz

private theorem guard (hp : s.pc = pc 197) :
    ∃ t k, Steps image s k k t ∧ t.pc = pc 202 ∧ Hold s t ∧
      t.getReg .x4 = s.getReg .x4 ∧ t.getReg .x28 = s.getReg .x28 := by
  have a := symRun_sound cmpGuard (here 197 1 (by decide)) s hp True.intro
  let u := cmpGuard.res.toState s
  have p : u.pc = if !(s.getReg .x28 == s.getReg .x31) then pc 202 else pc 198 := rfl
  split at p
  · exact ⟨_,_,a,p,⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩,rfl,rfl⟩
  · have d := symRun_sound putGuard (here 198 4 (by decide)) u p True.intro
    refine ⟨_,_,a.trans d,rfl,⟨?_,?_⟩,rfl,rfl⟩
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
    ∃ t, Run h s t n ∧ t.pc = pc 203 ∧ Hold s t := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    obtain ⟨u,_,a,pu,au,xu,yu⟩ := path hp slot
    obtain ⟨v,_,d,pv,av,xv,yv⟩ := guard pu
    have e := symRun_sound cmpLoop (here 202 1 (by decide)) v pv True.intro
    let z := cmpLoop.res.toState v
    have hold : Hold s z := (au.trans av).trans ⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩
    have run : Run h s z 0 := .steps ((a.trans d).trans e)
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
      rw [Nat.add_comm n 1]
      exact ⟨_,(run.trans b).trans c,pt,hr.trans ht⟩

#print axioms chain
end Alias29.U2752.Signer.Scan.RingRows
