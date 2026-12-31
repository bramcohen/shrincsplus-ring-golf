import SignLogPackControl2752
import SignLogImage2752

/-! Check every instruction of the shared pack routine. See SignLogPackControl2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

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

theorem index_of_fetch {im : Image} {s : MachineState} {i : Instruction}
    (insidePC : 0x621c ≤ s.pc.toNat ∧ s.pc.toNat < 0x69cc)
    (op : fetch im s = some i) :
    ∃ j : ℕ, j < 492 ∧ s.pc = 0x621c + BitVec.ofNat 64 (4*j) ∧
      BitVec.ofNat 64 (0x621c+4*j) = s.pc := by
  unfold fetch at op
  split at op
  next align =>
    let j := (s.pc.toNat - 0x621c)/4
    have length : j < 492 := by unfold j; omega
    have addr : BitVec.ofNat 64 (0x621c+4*j) = s.pc := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      unfold j
      omega
    refine ⟨j,length,?_,addr⟩
    rw [← addr,BitVec.ofNat_add]
    rfl
  · contradiction

#print axioms checkWords_at
#print axioms index_of_fetch
def strip := (image.code.drop 5255).take 492

theorem strip_length : strip.length = 492 := by
  rw [strip,List.length_take,List.length_drop,code_length]
  decide

theorem strip_here : CodeAt image 0x621c strip :=
  CodeAt.of_take (by decide) (by decide) (by rw [strip_length]; decide)
    (by rw [strip_length]; rfl)

theorem strip_old : CodeAt Signer.image 0x621c strip :=
  CodeAt.of_take (by decide) (by decide) (by rw [strip_length]; decide)
    (by rw [strip_length]; rfl)

theorem strip_ok : checkWords 0x621c strip = true := by decide +kernel

theorem control {old : Image} (source : CodeAt old 0x621c strip) {s : MachineState} {i : Instruction} (ok : Safe s)
    (op : fetch old s = some i) :
    fetch image s = some i ∧ i ≠ .base .ECALL ∧ ∀ t, ordinaryStep s i = some t → Safe t ∨ t.pc = 0x74ac := by
  obtain ⟨j,hj,pc,eq⟩ := index_of_fetch (of_decide_eq_true ok.pc) op
  have len : j < strip.length := by rw [strip_length]; exact hj
  have word : strip[j]? = some strip[j] := List.getElem?_eq_getElem len
  have dec := (CodeAt.fetch_at source j _ word s pc).symm.trans op
  refine ⟨(CodeAt.fetch_at strip_here j _ word s pc).trans dec,?_⟩
  have test := checkWords_at strip_ok word
  rw [checkWord,dec,eq] at test
  cases e : classify i with
  | none => simp [e] at test
  | some m =>
    refine ⟨?_,?_⟩
    · intro ec
      subst i
      change (none : Option Micro) = some m at e
      contradiction
    intro t step
    apply ok.next (m := m)
    · simpa [e] using test
    · rw [classify_sound e] at step
      exact step

theorem lift_one {s t : MachineState} {i : Instruction} (ok : Safe s)
    (op : fetch Signer.image s = some i) (step : ordinaryStep s i = some t) :
    fetch image s = some i ∧ (Safe t ∨ t.pc = 0x74ac) := by
  obtain ⟨eq,_,next⟩ := control strip_old ok op
  exact ⟨eq,next t step⟩

#print axioms control
#print axioms strip_length
#print axioms strip_here
#print axioms strip_old
#print axioms strip_ok
#print axioms lift_one
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack
