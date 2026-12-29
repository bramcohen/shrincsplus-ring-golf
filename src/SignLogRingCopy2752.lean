import SignLogRingRows2752

/-! Transfer each ten-instruction copy. Identify the endpoint of the
reference walk by determinism. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Row2.LogCharge
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge short_run)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {s t u : MachineState} {a n i : Nat} {m : Mode}

theorem same_end {k c d : Nat} (r : Steps image s k c t) (q : Steps image s k d u) :
    t = u := by
  induction r generalizing d with
  | refl => cases q; rfl
  | step op step _ ih =>
    cases q with
    | step op' step' tail =>
      cases Option.some.inj (op.symm.trans op')
      cases Option.some.inj (step.symm.trans step')
      exact ih tail

theorem charge_short (h : Hash) (run : Steps image s n n t)
    (low : 0x6a8c ≤ s.pc.toNat) (high : s.pc.toNat+4*n ≤ 0x6d98) (lim : n ≤ 40) :
    Charge h s t 0 n := by
  obtain ⟨path,pre⟩ := short_run h run low high lim
  exact ⟨fun post ok => .steps path (.next ok),n,pre,by omega⟩

theorem charge_walk (h : Hash) (left : Nat) (data : Input a n m) (eq : i+left = n)
    (cur : Cursor m a n i s) (run : Steps image s (10*left) (10*left) t) :
    Charge h s t 0 (10*left) := by
  induction left generalizing s i with
  | zero =>
    rw [Nat.mul_zero] at run ⊢
    cases run
    exact ⟨fun _ ok => .next ok,0,Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Prefix.refl,le_rfl⟩
  | succ left ih =>
    have hi : i < n := by omega
    have pc := cur.pc.trans (if_pos hi)
    obtain ⟨u,step,r⟩ := turn pc (by rw [cur.read,cur.write]; exact safe data hi)
    have one := charge_short h step (by rw [pc]; cases m <;> decide)
      (by rw [pc]; cases m <;> decide) (by decide)
    have next := r.advance data cur hi
    obtain ⟨v,path,_,_⟩ := walk left data (by omega : i+1+left = n) next
    have joined : Steps image s (10*(left+1)) (10*(left+1)) v :=
      (step.trans path).of_eq (by omega) (by omega)
    have last : v = t := same_end joined run
    subst v
    exact (one.trans (ih (by omega : i+1+left = n) next path)).weaken (by omega)

#print axioms same_end
#print axioms charge_short
#print axioms charge_walk
end Alias29.U2752.Signer.Scan.Row2.LogCharge
