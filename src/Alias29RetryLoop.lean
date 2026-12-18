import Alias29RetrySplice
namespace Alias29.Images.Loop
open Digest Hot Retry ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
noncomputable section
set_option maxHeartbeats 100000
set_option maxRecDepth 3500

variable {step : Body} {q : Word → Query} {P : Guard} {s : Hot.Filter} {n k : Nat}
    {i : Word} {x : Accepted} {m : Miss} {u : MachineState} {c d : ExecCost}

theorem purePost {t : MachineState} (o : Option Sig) (h : Done t o)
    (a : Budget n k c) {M : Nat} :
    SimRun Sign.image t (pure o) M (fun u b e => Post n k u b (c.add e)) := by
  refine (SimRun.of_steps_val o (Steps.refl (image:=Sign.image) t)).conseq (Nat.zero_le _) ?_
  rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
  change Post _ _ _ _ (c.add ExecCost.zero)
  rw [ExecCost.add_zero]
  exact ⟨h,a⟩

theorem hitRun (impl : Implements step q P) (ih : Runs step q P k) (r : ReadyAt q s n (k+1) i u)
    (p : P u) {t z : MachineState} (same : Caller.Same u z)
    (h : good (limbs (answer (raw z)))) (ok : s.pick (answer (raw z)) = true)
    (hc : c.calls ≤ n) (a : ScanBudget c)
    (idx : (z.getReg .x18).toNat+1 = (u.getReg .x18).toNat+c.calls)
    (g : Caller.Signed z t ⟨answer (raw z),h⟩) :
    SimRun Sign.image t
      (respond step (program step q k) s n i (some (z.getReg .x18,raw z)))
      (fuel n (k+1)-c.steps) (fun w o e => Post n (k+1) w o (c.add e)) := by
  have e : left n i (z.getReg .x18) = n-c.calls := by rw [left,idx,r.counter];omega
  have state := liftHit r same g hc idx
  have body := impl t s (n-c.calls) k (z.getReg .x18) ⟨answer (raw z),h⟩ state ok ⟨u,z,p,same,g,rfl,rfl⟩
  rw [respond,dif_pos h]
  dsimp only
  refine SimRun.splice body (by unfold fuel stepFuel;unfold ScanBudget at a;omega) ?_
  rintro w o d ⟨res,bd⟩ hd
  cases o with
  | stop =>
    have hdone : Done w none := res
    have hpost := purePost none hdone (endCost (k:=k) hc a bd)
      (M:=fuel n (k+1)-c.steps-d.steps)
    simp only [ExecCost.add_assoc] at hpost
    exact hpost
  | won b =>
    have hdone : Done w (some b) := res
    have hpost := purePost (some b) hdone (endCost (k:=k) hc a bd)
      (M:=fuel n (k+1)-c.steps-d.steps)
    simp only [ExecCost.add_assoc] at hpost
    exact hpost
  | miss m =>
    rw [e]
    exact missRun ih hc a bd hd res.1 res.2

theorem run (impl : Implements step q P) (k : Nat) : Runs step q P k := by
  induction k with
  | zero =>
    intro s n i u r _
    have := r.tries
    omega
  | succ k ih =>
    intro s n i u r p
    have hn := r.work
    cases n with
    | zero => omega
    | succ n =>
      have scanRun := Caller.full (n+1) u s r.pc (table_load (lutAt r.data)) (roAt r.data) r.masks
        hn r.count.1 (alphabetSign r.data) r.pointer
      rw [r.query,r.counter] at scanRun
      rw [program]
      refine SimRun.splice scanRun (by unfold fuel;omega) ?_
      rintro t o c ⟨hc,hb,hs,cy,z,same,branch⟩ _
      have a : ScanBudget c := ⟨hb,hs,cy⟩
      rcases branch with ⟨g,rfl,ok,idx,done⟩|⟨rfl,_,halt⟩
      · exact hitRun impl ih r p same g ok hc a idx done
      · have bad : Done t none := ⟨halt.1,halt.2.1,halt.2.2.1⟩
        exact purePost none bad (by unfold Budget;omega)

#print axioms run
end
end Alias29.Images.Loop
