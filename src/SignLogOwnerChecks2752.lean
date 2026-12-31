import SignLogOwnerWindow2752

/-! Four shared instruction windows. See SignLogOwnerReturn2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000

theorem helper : Checked 0x151c 18 := by
  have len : (window 0x151c 18).length = 18 := by
    rw [window,List.length_take,List.length_drop,Signer.code_length]
    decide
  refine ⟨len,?_,by decide +kernel⟩
  · exact CodeAt.of_take (by decide) (by decide) (by rw [len]; decide) (by rw [len]; rfl)

theorem four : Checked 0x71a4 40 := by
  have len : (window 0x71a4 40).length = 40 := by
    rw [window,List.length_take,List.length_drop,Signer.code_length]
    decide
  refine ⟨len,?_,by decide +kernel⟩
  · exact CodeAt.of_take (by decide) (by decide) (by rw [len]; decide) (by rw [len]; rfl)

theorem five : Checked 0x725c 40 := by
  have len : (window 0x725c 40).length = 40 := by
    rw [window,List.length_take,List.length_drop,Signer.code_length]
    decide
  refine ⟨len,?_,by decide +kernel⟩
  · exact CodeAt.of_take (by decide) (by decide) (by rw [len]; decide) (by rw [len]; rfl)

theorem six : Checked 0x7314 102 := by
  have len : (window 0x7314 102).length = 102 := by
    rw [window,List.length_take,List.length_drop,Signer.code_length]
    decide
  refine ⟨len,?_,by decide +kernel⟩
  · exact CodeAt.of_take (by decide) (by decide) (by rw [len]; decide) (by rw [len]; rfl)

structure Windows (im : Image) : Prop where
  div : CodeAt im 0x151c (window 0x151c 18)
  h4 : CodeAt im 0x71a4 (window 0x71a4 40)
  h5 : CodeAt im 0x725c (window 0x725c 40)
  h6 : CodeAt im 0x7314 (window 0x7314 102)

theorem control {old im : Image} (source : Windows old) (shared : Windows im) {s : MachineState} {i : Instruction} (ok : Here s)
    (op : fetch old s = some i) :
    fetch im s = some i ∧ i ≠ .base .ECALL ∧ ∀ t, ordinaryStep s i = some t → Next t := by
  rcases ok with main | aux
  · have orig : Here s := Or.inl main
    simp only [pathPC,decide_eq_true_eq] at main
    rcases main with a|a|a
    · exact four.control source.h4 shared.h4 (by decide) a.1 a.2 orig op
    · exact five.control source.h5 shared.h5 (by decide) a.1 a.2 orig op
    · exact six.control source.h6 shared.h6 (by decide) a.1 a.2 orig op
  · have band : 0x151c ≤ s.pc.toNat ∧ s.pc.toNat < 0x1564 := of_decide_eq_true aux.1
    exact helper.control source.div shared.div (by decide) band.1 band.2 (Or.inr aux) op

theorem lift_one {im : Image} (shared : Windows im) {s t : MachineState} {i : Instruction} (ok : Here s)
    (op : fetch Signer.image s = some i) (step : ordinaryStep s i = some t) :
    fetch im s = some i ∧ Next t := by
  obtain ⟨eq,_,next⟩ := control (old := Signer.image) ⟨helper.legacy,four.legacy,five.legacy,six.legacy⟩ shared ok op
  exact ⟨eq,next t step⟩

#print axioms control
#print axioms helper
#print axioms four
#print axioms five
#print axioms six
#print axioms lift_one
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
