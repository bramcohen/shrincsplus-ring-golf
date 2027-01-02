import VerifierRingCost2752
import VerifierRingWalk2752

/-! A successful verifier parse reaches the first instruction of
the owner opening after exactly 545 one-block HASH calls. -/
namespace Alias29.U2752.Verifier.RingCost
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Accepted good)
open Forward (value)
set_option autoImplicit false
set_option maxRecDepth 14500
set_option maxHeartbeats 1450000

variable {z y : MachineState} {input : ShrincsGolf.Input size .verify}
  {a : Accepted} {w : Wire.Sig2752 (Descriptors.profileIndex a)}

/-- From the first forward instruction, account for the guard and the
remaining 45 pairs together so that the last digit is counted once. -/
theorem ring (r : Unpack.RingEntry z y input a w) (caps : Forward.Caps z) (h : Hash) :
    ∃ t i j, RingWalk.AtOwner z t input a w h ∧ i ≤ 17505 ∧ j ≤ 18593 ∧
      Unary.Run h y t i j 544 := by
  have f := r.forward caps
  have d : Unary.digit y = value a 46 := f.digits 46 (by decide)
  have small := d.trans_le f.last.2.1
  obtain ⟨u,v,k,g,done,keep,_,hk,first⟩ := Unary.from_ring r.pc small h
  obtain ⟨t,out,rest,_⟩ := RingWalk.to_owner (r.next f g done keep)
  have run := first.trans rest
  have count : Unary.count y = value a 46 + 13 := congrArg (· + 13) d
  have calls := blocks a
  have bound := price a (Unary.bonus y) (by unfold Unary.bonus; split <;> decide)
  dsimp only at bound
  rw [show Unary.count y + RingWalk.blocks a 45 = 544 by omega] at run
  exact ⟨t,_,_,out,by omega,by omega,run⟩

/-- Include the message HASH and both unpack loops. The continuation
has exactly the supplied fuel and the original fixed answer function. -/
theorem from_loader (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (g : good (Locate.answer h input)) :
    let a : Accepted := ⟨Locate.answer h input,g⟩
    let z := initialState (submission kg sg image) .verify input
    ∀ w : Wire.Sig2752 (Descriptors.profileIndex a), Wire.unpack _ input.2.2 = some w →
      ∃ t i j, RingWalk.AtOwner z t input a w h ∧ i ≤ 78526 ∧ j ≤ 185329 ∧
        ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+i) z) =
          (evalWithAnswerFn h (Riscv.execute image fuel t)).charge j 545 := by
  intro a z w parsed
  obtain ⟨y,i,j,r,hi,hj,run⟩ := Unpack.advance kg sg input h g w parsed
  obtain ⟨t,k,c,out,hk,hc,walk⟩ := ring r (Forward.Caps.initial kg sg input) h
  refine ⟨t,k+i,j+(c+130*544),out,by omega,by omega,?_⟩
  intro fuel
  have full := run (fuel+k)
  rw [walk.execute,Execution.charge_charge] at full
  rw [← Nat.add_assoc fuel _ i]
  exact full

end Alias29.U2752.Verifier.RingCost
