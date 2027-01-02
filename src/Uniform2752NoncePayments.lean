import Uniform2752NonceScanWords

/-! First common payment slot, even on rejection. See NonceRun2752.md. -/
namespace Uniform2752.Reader.PM
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest (extend)
open Alias29.U2752.LogCap (answer saltAt tailEntry)
open Alias29.U2752.Top (root scanFull)
open Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
variable {D : Finset Query} {B : Type} {p : P} {f g : Tab D}
open Alias29.U2752.LogCap (Active)
open Uniform2752.Digest (Mark)
open Uniform2752.GiveUp.Phys (selectPhys)
variable (sk : SecretKey) (m : Message)

def payments (h : Hash) (tag : Mark) : ℕ → ℕ → ℕ → Loop.History P → List P
  | 0,_,_,_ => []
  | n+1,i,j,fs =>
    if Active i j then
      match selectPhys tag fs (answer (tailEntry sk m) h i) with
      | none => payments h tag n (i+1) j fs
      | some q =>
        q :: match evalWithAnswerFn h (visit sk m (saltAt (tailEntry sk m) h i)
            (answer (tailEntry sk m) h i) q) with
          | .inr _ => []
          | .inl stage => payments h tag n (i+1) (j+1) ((q,stage)::fs)
    else []

def signPayments (h : Hash) : List P :=
  match evalWithAnswerFn h (root scanFull sk) with
  | none => []
  | some pair => payments sk m h (Alias29.U2752.Signer.TopTokens.mark pair) (2^25) 0 0 []

variable (r : Fibre B p f g)
include r

theorem commonPay (tag : Mark) (n i j : ℕ) (fs : Loop.History P)
    (paid : p ∈ payments sk m (extend D ∅ f) tag n i j fs) :
    ∃ k : ℕ, j+k < 15 ∧
      (payments sk m (extend D ∅ f) tag n i j fs)[k]? = some p ∧
      (payments sk m (extend D ∅ g) tag n i j fs)[k]? = some p := by
  induction n generalizing i j fs with
  | zero => simp [payments] at paid
  | succ n ih =>
    by_cases active : Active i j
    · simp only [payments,if_pos active,r.answerEq,r.saltEq] at paid ⊢
      cases e : selectPhys tag fs (answer (tailEntry sk m) (extend D ∅ g) i) with
      | none =>
        rw [e] at paid
        exact ih _ _ _ paid
      | some q =>
        rw [e] at paid
        by_cases eq : p = q
        · exact ⟨0,active.1,congrArg some eq.symm,congrArg some eq.symm⟩
        simp only [List.mem_cons,eq,false_or] at paid
        rw [r.otherVisit sk m _ _ q eq] at paid ⊢
        cases v : evalWithAnswerFn (extend D ∅ g)
            (visit sk m (saltAt (tailEntry sk m) (extend D ∅ g) i)
              (answer (tailEntry sk m) (extend D ∅ g) i) q) with
        | inr out => rw [v] at paid; cases paid
        | inl stage =>
          rw [v] at paid
          obtain ⟨k,small,left,right⟩ := ih (i+1) (j+1) ((q,stage)::fs) paid
          exact ⟨k+1,by omega,left,right⟩
    · simp only [payments,if_neg active,List.not_mem_nil] at paid

theorem commonSlot (paid : p ∈ signPayments sk m (extend D ∅ f)) :
    ∃ k : Fin 15, (signPayments sk m (extend D ∅ f))[k.val]? = some p ∧
      (signPayments sk m (extend D ∅ g))[k.val]? = some p := by
  unfold signPayments at paid ⊢
  rw [r.top] at paid ⊢
  cases e : evalWithAnswerFn (extend D ∅ g) (root scanFull sk) with
  | none => rw [e] at paid; cases paid
  | some pair =>
    rw [e] at paid
    obtain ⟨k,lt,left,right⟩ := commonPay sk m r (Alias29.U2752.Signer.TopTokens.mark pair)
      (2^25) 0 0 [] paid
    exact ⟨⟨k,by omega⟩,left,right⟩

#print axioms commonPay
#print axioms commonSlot
end
end Uniform2752.Reader.PM
