import SignLogCapWalkChain2752
import SignLogCapMenuDescend2752

/-! Recover the exact cycle and block bounds of MenuChain.run on the
installed image. Prefix agreement at fuel zero identifies the result
without repeating any of the chain's memory argument. -/
namespace Alias29.U2752.Signer.MenuChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.TargetStages.Issue.Menu.Chain (by_steps by_path)
open LogCap.OwnerWalk (Leg chain_steps chain_path)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {s t : MachineState} {hdr dest : Word} {base nonce d n : Nat} {x : Triple}

theorem charge_descend (q : Hash) (h : AtDegree s hdr dest base d n x) :
    ∃ t, Prefix SignerLog.image q ownerStop s t (steps d n) ∧
      Leg q s t n (ordinary d n) := by
  induction n generalizing s x with
  | zero =>
    obtain ⟨v,test,chk⟩ := degree h
    obtain ⟨u,last,_⟩ := exit h chk
    have time : 2+extra d 0 + 5 = steps d 0 := by
      unfold extra steps markCost
      split_ifs <;> omega
    have a := (by_steps q test (by rw [h.pc]; unfold extra; split <;> decide)).1
    have b := (by_steps q last (by rw [chk.pc]; decide)).1
    have i := chain_steps test (by rw [h.pc]; unfold extra; split <;> decide)
    have j := chain_steps last (by rw [chk.pc]; decide)
    refine ⟨u,time ▸ a.trans b,?_⟩
    exact Leg.steps q ((i.trans j).of_eq time (by simpa only [ordinary,steps,Nat.mul_zero] using time))
  | succ n ih =>
    obtain ⟨v,save,chk⟩ := degree h
    obtain ⟨b,call,cur,_,_⟩ := onward q h (t := v) chk.pc chk.ports chk.regs
    obtain ⟨t,rest,last⟩ := ih cur
    have price : extra d (n+1) + markCost d n = markCost d (n+1) := by
      unfold extra markCost
      split_ifs <;> omega
    have a := (by_steps q save (by rw [h.pc]; unfold extra; split <;> decide)).1
    have c := (by_path call (by rw [chk.pc,if_neg (Nat.succ_ne_zero n)]; decide)).1
    have i := chain_steps save (by rw [h.pc]; unfold extra; split <;> decide)
    have j := chain_path call (by rw [chk.pc,if_neg (Nat.succ_ne_zero n)]; decide)
    refine ⟨t,?_,?_⟩
    · rw [show steps d (n+1) = 2+extra d (n+1)+25+steps d n by unfold steps; omega]
      exact (a.trans c).trans rest
    · exact (((Leg.steps q i).trans j).trans last).weaken (by omega) (by unfold ordinary; omega)

theorem charge_run (q : Hash) (h : Ready s hdr base d nonce dest)
    (pre : Prefix SignerLog.image q ownerStop s t 243) : Leg q s t 8 259 := by
  obtain ⟨u,first,input,_,_⟩ := start q h
  obtain ⟨v,rest,last⟩ := charge_descend q input
  have a := (by_path first (by rw [h.pc]; decide)).1
  have i := chain_path first (by rw [h.pc]; decide)
  rw [steps,markCost,if_pos h.degree] at rest
  rw [ordinary,markCost,if_pos h.degree] at last
  have all : Prefix SignerLog.image q ownerStop s v 243 := a.trans rest
  have eq : t = v := congrArg Prod.fst ((pre 0).symm.trans (all 0))
  rw [eq]
  exact i.trans last

#print axioms charge_descend
#print axioms charge_run
end Alias29.U2752.Signer.MenuChain
