import SignLogA5OwnerCuts2752
import SignLogRingShort2752
import SignLogMenuClear2752

/-! Keep the empty trace at the endpoints of the row copy and menu clear.
See SignLogA5Rows2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open RowWindow (Charge)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
variable {s t u : MachineState} {h : Hash} {n m : ℕ}

structure Quiet (h : Hash) (s t : MachineState) (n : ℕ) : Prop where
  bill : Charge h s t 0 n
  dry : Dry h s t n

theorem Quiet.ofSteps (run : Steps image s n n t) (pre : Issue.Prefix image h Issue.ownerStop s t n) :
    Quiet h s t n :=
  ⟨⟨fun _ ok => .steps run (.next ok),n,pre,by omega⟩,drySteps pre run⟩

theorem Quiet.trans (a : Quiet h s t n) (b : Quiet h t u m) : Quiet h s u (n+m) :=
  ⟨a.bill.trans b.bill,a.dry.trans b.dry⟩

theorem Quiet.refl : Quiet h s s 0 := .ofSteps (.refl _) .refl

theorem Quiet.cast (a : Quiet h s t n) (eq : n = m) : Quiet h s t m := eq ▸ a

#print axioms Quiet.cast
#print axioms Quiet.ofSteps
#print axioms Quiet.trans
#print axioms Quiet.refl
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Alias29.U2752.Signer.Scan.Row2.LogCharge
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge short_run)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Quiet)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

section
variable {s t u : MachineState} {a n i : Nat} {m : Mode}
theorem quietShort (h : Hash) (run : Steps image s n n t)
    (low : 0x6a8c ≤ s.pc.toNat) (high : s.pc.toNat+4*n ≤ 0x6d98) (lim : n ≤ 40) :
    Quiet h s t n := by
  obtain ⟨path,pre⟩ := short_run h run low high lim
  exact .ofSteps path pre

theorem quietWalk (h : Hash) (left : Nat) (data : Input a n m) (eq : i+left = n)
    (cur : Cursor m a n i s) (run : Steps image s (10*left) (10*left) t) :
    Quiet h s t (10*left) := by
  induction left generalizing s i with
  | zero =>
    rw [Nat.mul_zero] at run ⊢
    cases run
    exact .refl
  | succ left ih =>
    have hi : i < n := by omega
    have pc := cur.pc.trans (if_pos hi)
    obtain ⟨u,step,r⟩ := turn pc (by rw [cur.read,cur.write]; exact safe data hi)
    have one := quietShort h step (by rw [pc]; cases m <;> decide)
      (by rw [pc]; cases m <;> decide) (by decide)
    have next := r.advance data cur hi
    obtain ⟨v,path,_,_⟩ := walk left data (by omega : i+1+left = n) next
    have joined : Steps image s (10*(left+1)) (10*(left+1)) v :=
      (step.trans path).of_eq (by omega) (by omega)
    have last : v = t := same_end joined run
    subst v
    rw [show 10*(left+1) = 10+10*left by omega]
    exact one.trans (ih (by omega : i+1+left = n) next path)

end

variable {s t u : MachineState} {a h : Nat} {p : Word}

private theorem siblingOther (c : Copied .siblings 8288 0 44 s t)
    (away : p.toNat < 0x70060 ∨ 0x70480 ≤ p.toNat) : t.getMem p = s.getMem p := by
  apply c.other
  intro j _ hj d hd e
  have := hd.bounds
  rw [e, dst_nat (by omega) hd] at away
  simp only at away
  omega

private theorem setupOther (s : MachineState) (away : p.toNat < 0x70018 ∨ 0x70030 ≤ p.toNat) :
    copy s 8192 0x70018 p = s.getMem p := by
  apply copy_other
  intro d hd e
  rw [e] at away
  rcases hd with rfl|rfl|rfl <;> exact absurd away (by decide)

/-- From `row2` through the exit of `copyrow`. The ordinary ring routine
must leave an aligned source buffer for the active labels in x19. -/
theorem quietCopy (q : Hash) (pc : s.pc = 0x6cf8) (base : s.getReg .x2 = 0x18d0)
    (height : (s.getMem 4376).toNat = h) (lo : 4 ≤ h) (hi : h ≤ 6)
    (work : 0x80000 ≤ (s.getReg .x19).toNat) (aligned : (s.getReg .x19).toNat % 8 = 0)
    (bound : (s.getReg .x19).toNat + 32*(8*2^h) ≤ 2^24) :
    ∃ t, Quiet q s t (457+80*2^h) ∧ Output s t h := by
  let a := (s.getReg .x19).toNat
  obtain ⟨init, cur, first⟩ := start_run pc
  obtain ⟨u, sib, last, written⟩ := walk 44 (show Input 8288 44 .siblings from ⟨rfl, rfl⟩) rfl cur
  have state : u.getReg .x2 = 0x18d0 := (written.regs .x2 (by decide)).trans base
  have srcEq : u.getReg .x19 = word a := by
    rw [written.regs .x19 (by decide), word,
      show a = (s.getReg .x19).toNat from rfl, BitVec.ofNat_toNat]
    rfl
  have hu : (u.getMem 4376).toNat = h := by
    rw [siblingOther (p := 4376) written (by decide), first,
      setupOther (p := 4376) _ (by decide), height]
  obtain ⟨middle, cur', owners⟩ := size_run (last.pc.trans (if_neg (by decide))) state hu lo hi srcEq
  have cap := (height_bounds lo hi).2
  have data : Input a (8*2^h) .labels := ⟨work, aligned, bound, cap⟩
  obtain ⟨t, rows, done, copied⟩ := walk (8*2^h) data (by omega) cur'
  have beginRun := quietShort q init (by rw [pc]; decide) (by rw [pc]; decide) (by decide)
  have siblings := quietWalk q 44 (show Input 8288 44 .siblings from ⟨rfl,rfl⟩) rfl cur sib
  have pos : u.pc = 0x6d50 := last.pc.trans (if_neg (by decide))
  have setSize := quietShort q middle (by rw [pos]; decide) (by rw [pos]; decide) (by decide)
  have labels := quietWalk q (8*2^h) data (by omega) cur' rows
  have allSteps : Steps image s (457+80*2^h) (457+80*2^h) t :=
    (((init.trans sib).trans middle).trans rows).of_eq (by omega) (by omega)
  obtain ⟨z,old,out⟩ := Row2.run pc base height lo hi work aligned bound
  rw [same_end old allSteps] at out
  have quiet := ((beginRun.trans siblings).trans setSize).trans labels
  refine ⟨t,?_,out⟩
  exact quiet.cast (by omega)

#print axioms quietShort
#print axioms quietWalk
#print axioms quietCopy
end Alias29.U2752.Signer.Scan.Row2.LogCharge
