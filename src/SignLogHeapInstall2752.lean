import SignLogHeapRows2752

/-! See docs/reduction/SignLogHeadInstall2752.md. -/
namespace Alias29.U2752.LogHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.PathWindow (slice slice_at slice_run Quiet)
open LowerFrames (choose w pc atRow atTip count count_le addr low high aligned valid put cut tip short bias leaf)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

variable {s t : MachineState} {l : Layer} {j : Nat} {p first level : Word}

def limit (l : Layer) (j : Nat) (p : Word) := p + (w (capacity l j) <<< (5 : Nat))
def output (l : Layer) (j : Nat) (p : Word) := limit l j p + (w (capacity l j) <<< (5 : Nat))
def stop (l : Layer) (j : Nat) (p : Word) := output l j p + (w (capacity l j) <<< (2 : Nat))
def advance (l : Layer) (j : Nat) (p : Word) := stop l j p + (w (capacity l j) <<< (2 : Nat))
def common (l : Layer) (j : Nat) (p off old : Word) : Word :=
  if off = 24#64 then 0
  else if off = 16#64 then high old (((w j >>> (1 : Nat)) <<< (6 : Nat)) + 0x92000)
  else if off = 56#64 then low old (stop l j p)
  else if off = 48#64 then high (low old (output l j p)) (output l j p)
  else if off = 8#64 then high (low old (limit l j p)) (w (modulus l j))
  else if off = 0#64 then high (low old p) p
  else old

private theorem put_exec (l : Layer) :
    symRun {} (part l (atRow l) 20) (pc l (atRow l)) 20 = some (put l) := by
  cases l <;> rfl

theorem put_mem (a : s.getReg .x4 = addr j) (ix : s.getReg .x8 = w j)
    (ptr : s.getReg .x9 = p) (m : s.getReg .x17 = w (modulus l j))
    (cap : s.getReg .x18 = w (capacity l j)) (off : Word) :
    ((put l).toState s).getMem (addr j + off) =
      common l j p off (s.getMem (addr j + off)) := by
  simp only [Result.toState_getMem,put,LowerFrames.install.res,memEval_cons,memEval_nil,Addr.eval,E.eval,
    BinOp.eval,a,ix,ptr,m,cap,BitVec.add_right_inj]
  unfold common
  split_ifs <;> first | rfl | (subst off; rfl) | (subst off; rw [BitVec.add_zero]; rfl)

theorem put_steps (hp : s.pc = pc l (atRow l)) (hj : j < count l) (a : s.getReg .x4 = addr j)
    (m : s.getReg .x17 = w (modulus l j)) :
    Steps (block l) s 20 20 ((put l).toState s) ∧
    ((put l).toState s).pc = if j < count l / 2 then pc l (atRow l+20) else pc l (atTip l) := by
  have h := hj.trans_le (count_le l)
  have ok : (put l).obligs s := by
    simp only [Result.obligs,put,LowerFrames.install.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,aligned h a,?_⟩
    all_goals exact valid h a _ _ (by decide) (by decide) (by decide)
  refine ⟨symRun_sound (put_exec l) (here l _ _ (by cases l <;> decide)) s hp ok,?_⟩
  change (if (s.getReg .x17 == 0) then pc l (atTip l) else pc l (atRow l+20)) = _
  simp only [m,beq_iff_eq,tip_test]
  split_ifs <;> first | rfl | omega

private theorem tip_exec (l : Layer) :
    symRun {} (part l (atTip l) 4) (pc l (atTip l)) 4 = some (tip l) := by
  cases l
  · exact LowerFrames.tip2
  · exact LowerFrames.tip1
  · exact LowerFrames.tip0

private theorem short_exec (l : Layer) :
    symRun {} (part l (atTip l+4) 1) (pc l (atTip l+4)) 1 = some (short l) := by
  cases l
  · exact LowerFrames.short2
  · exact LowerFrames.short1
  · exact LowerFrames.short0

theorem tip_position (hp : s.pc = pc l (atTip l)) (hj : j < 1984) (a : s.getReg .x4 = addr j)
    (ix : s.getReg .x8 = w j) (head : s.getReg .x13 = first) :
    ∃ t k, Steps (block l) s k k t ∧ k ≤ 5 ∧ t.pc = pc l (atTip l+5) ∧
      t.getReg .x19 = leaf l j first ∧ RegsPreserved [.x19,.x20] s t ∧
      ∀ off : Word, t.getMem (addr j + off) =
        if off = 16#64 then low (s.getMem (addr j + off)) 0 else s.getMem (addr j + off) := by
  let u := (tip l).toState s
  have ok : (tip l).obligs s := by
    cases l <;> exact ⟨aligned hj a,valid hj a 16 4 (by decide) (by decide) (by decide)⟩
  have run : Steps (block l) s 4 4 u := by
    have h := symRun_sound (tip_exec l) (here l _ _ (by cases l <;> decide)) s hp ok
    cases l <;> exact h
  have next : u.pc = if j < cut l then pc l (atTip l+4) else pc l (atTip l+5) := by
    have eq : u.pc = if !(s.getReg .x8).ult (w (cut l)) then pc l (atTip l+5) else pc l (atTip l+4) := by
      cases l <;> rfl
    have bound : cut l < 2^64 := by cases l <;> decide
    rw [eq,ix,BitVec.ult,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt bound]
    by_cases small : j < cut l <;> simp [small]
  have mem (off : Word) : u.getMem (addr j + off) =
      if off = 16#64 then low (s.getMem (addr j + off)) 0 else s.getMem (addr j + off) := by
    have same : u.mem = (LowerFrames.tip0.res.toState s).mem := by cases l <;> rfl
    rw [MachineState.getMem,same]
    change (LowerFrames.tip0.res.toState s).getMem _ = _
    simp only [Result.toState_getMem,LowerFrames.tip0.res,memEval_cons,memEval_nil,Addr.eval,E.eval,
      BinOp.eval,a,BitVec.add_right_inj]
    split_ifs <;> first | rfl | (subst off; rfl)
  by_cases small : j < cut l
  · rw [if_pos small] at next
    have last : Steps (block l) u 1 1 ((short l).toState u) := by
      have ok : (short l).obligs u := by cases l <;> trivial
      have h := symRun_sound (short_exec l) (here l _ _ (by cases l <;> decide)) u next ok
      cases l <;> exact h
    refine ⟨_,_,run.trans last,by decide,by cases l <;> rfl,?_,?_,?_⟩
    · rw [leaf,if_pos small,← ix]
      cases l <;> first | rfl | exact (BitVec.add_zero (s.getReg .x8)).symm
    · intro r hr
      cases l <;> cases r <;> first | exact absurd hr (by decide) | rfl
    · intro off
      exact (show ((short l).toState u).getMem (addr j + off) = u.getMem (addr j + off)
        by cases l <;> rfl).trans (mem off)
  · rw [if_neg small] at next
    refine ⟨_,_,run,by decide,next,?_,?_,mem⟩
    · rw [leaf,if_neg small,← ix,← head]
      cases l <;> rfl
    · cases l <;> exact SymState.regsPreserved (st := _) (by rfl) s _

end Alias29.U2752.LogHeap
