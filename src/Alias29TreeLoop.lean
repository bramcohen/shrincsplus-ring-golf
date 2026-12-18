import Alias29TreeRound
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
noncomputable section
set_option maxHeartbeats 135000
set_option maxRecDepth 3700

def Routines.loop (d : Routines) : Nat → Nat → List Nat → List Value → OracleComp HashSpec (List Value)
  | 0,_,_,xs => pure xs
  | k+1,i,co,xs => d.prepare i co >>= fun a => d.node i a >>= fun v => d.loop k (i+1) a (xs++[v])

def groups (i : Nat) := 35 - (i+11)/12
def bladeFuel (k i : Nat) := k*60543+groups i*210022
def paid (k i : Nat) (c : ExecCost) := Cash c (k*927+groups i*13) (k*74443+groups i*210022)
theorem advance {i : Nat} (hi : i < 412) : groups i = groups (i+1)+refresh i := by
  unfold groups refresh
  split <;> omega

theorem sumFee {i : Nat} (hi : i < 412) {a b c : ExecCost} {k : Nat}
    (h : Cash a (13*refresh i) (prepFuel i)) (g : Cash b 927 74437) (r : paid k (i+1) c) :
    paid (k+1) i (a.add (b.add c)) := by
  unfold paid at *
  rw [advance hi]
  unfold Cash at *
  unfold prepFuel at h
  simp only [ExecCost.add]
  omega

variable {d : Routines} {m : Mode} {sk : SecretKey} {s t : MachineState} {i : Nat} {xs : List Value}
    {old : List Nat}

theorem loopRun (p : Parts d m sk) (k : Nat) (h : Inv m sk s t i xs)
    (all : AllLegal xs) (eq : i+k = 412) (pc : t.pc = nextPC m i) (w : Warm d t i old) :
    SimRun m.image t (d.loop k i old xs) (bladeFuel k i) (fun u ys c =>
      u.pc = pos m 70 ∧ Inv m sk s u 412 ys ∧ AllLegal ys ∧ paid k i c) := by
  induction k generalizing i t old xs with
  | zero =>
    have e : i=412 := by omega
    subst i
    rw [Routines.loop]
    refine (SimRun.of_steps_val xs (Steps.refl t)).conseq (Nat.zero_le _) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨pc,h,all,by unfold paid Cash;decide⟩
  | succ k ih =>
    have hi : i < 412 := by omega
    rw [nextPC,if_pos hi] at pc
    rw [Routines.loop]
    have f : bladeFuel (k+1) i = prepFuel i + 60537 + bladeFuel k (i+1) := by
      unfold bladeFuel prepFuel
      rw [advance hi]
      omega
    refine SimRun.splice (prepRound p h hi pc w) (by omega) ?_
    rintro u co a ⟨pcu,hu,x,tape,fee⟩ ha
    refine SimRun.splice (oneLeaf p hu hi pcu x tape) (by omega) ?_
    rintro v val b ⟨pcv,hv,wv,legal,fee'⟩ hb
    have seen : AllLegal (xs++[val]) := by
      intro y hy
      rcases List.mem_append.mp hy with h|h
      · exact all y h
      · rw [List.mem_singleton] at h;exact h.symm ▸ legal
    refine (ih hv seen (by omega) pcv wv).conseq (by omega) ?_
    rintro z ys c ⟨pcz,hz,ok,cy⟩ _
    exact ⟨pcz,hz,ok,sumFee hi fee fee' cy⟩
#print axioms loopRun
end
end Alias29.Images.Tree
