import SignLogOwnerControl2752
import SignImage2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

def checkWord (a : ℕ) (w : BitVec 32) : Bool :=
  match decodeInstruction w >>= classify with
  | none => false
  | some m => allowed (BitVec.ofNat 64 a) m

def checkWords : ℕ → List (BitVec 32) → Bool
  | _, [] => true
  | a, w :: ws => checkWord a w && checkWords (a+4) ws

theorem checkWords_at {ws : List (BitVec 32)} {j a : ℕ} {w : BitVec 32}
    (good : checkWords a ws = true) (word : ws[j]? = some w) :
    checkWord (a+4*j) w = true := by
  induction ws generalizing a j with
  | nil => simp at word
  | cons x xs ih =>
    rw [checkWords, Bool.and_eq_true] at good
    cases j with
    | zero =>
      have eq : x = w := Option.some.inj word
      subst w
      exact good.1
    | succ j =>
      rw [show a+4*(j+1) = a+4+4*j by omega]
      exact ih good.2 word

def window (a n : ℕ) := (Signer.image.code.drop ((a-4096)/4)).take n

structure Checked (a n : ℕ) : Prop where
  len : (window a n).length = n
  legacy : CodeAt Signer.image (BitVec.ofNat 64 a) (window a n)
  test : checkWords a (window a n) = true

theorem Checked.step {a n : ℕ} (check : Checked a n) {im : Image}
    (log : CodeAt im (BitVec.ofNat 64 a) (window a n)) {s t : MachineState} {i : Instruction}
    (align : a % 4 = 0) (lower : a ≤ s.pc.toNat) (upper : s.pc.toNat < a+4*n)
    (ok : Here s) (op : fetch Signer.image s = some i) (step : ordinaryStep s i = some t) :
    fetch im s = some i ∧ Next t := by
  have aligned : s.pc.toNat % 4 = 0 := by
    unfold fetch at op
    split at op
    next h => exact h.2
    · contradiction
  let j := (s.pc.toNat-a)/4
  have len : j < (window a n).length := by rw [check.len]; unfold j; omega
  have eq : BitVec.ofNat 64 (a+4*j) = s.pc := by
    have addr : a+4*j = s.pc.toNat := by unfold j; omega
    apply BitVec.eq_of_toNat_eq
    rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt s.pc.isLt]
  have pc : s.pc = BitVec.ofNat 64 a + BitVec.ofNat 64 (4*j) := by
    rw [← eq,BitVec.ofNat_add]
  have word : (window a n)[j]? = some (window a n)[j] := List.getElem?_eq_getElem len
  have dec := (CodeAt.fetch_at check.legacy j _ word s pc).symm.trans op
  refine ⟨(CodeAt.fetch_at log j _ word s pc).trans dec,?_⟩
  have test := checkWords_at check.test word
  rw [checkWord,dec,eq] at test
  cases e : classify i with
  | none => simp [e] at test
  | some m =>
    apply ok.next (m := m)
    · simpa [e] using test
    · rw [classify_sound e] at step
      exact step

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

theorem lift_one {im : Image} (shared : Windows im) {s t : MachineState} {i : Instruction} (ok : Here s)
    (op : fetch Signer.image s = some i) (step : ordinaryStep s i = some t) :
    fetch im s = some i ∧ Next t := by
  rcases ok with main | aux
  · have orig : Here s := Or.inl main
    simp only [pathPC,decide_eq_true_eq] at main
    rcases main with a|a|a
    · exact four.step shared.h4 (by decide) a.1 a.2 orig op step
    · exact five.step shared.h5 (by decide) a.1 a.2 orig op step
    · exact six.step shared.h6 (by decide) a.1 a.2 orig op step
  · have band : 0x151c ≤ s.pc.toNat ∧ s.pc.toNat < 0x1564 := of_decide_eq_true aux.1
    exact helper.step shared.div (by decide) band.1 band.2 (Or.inr aux) op step

end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
