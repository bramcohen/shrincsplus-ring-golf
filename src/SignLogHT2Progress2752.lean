import SignLogIssueFuel2752
import SignLogTargetMatch2752

/-! Reduce selected visits to the actual HT2 entry, retaining the physical
failure history and using only reached call guards. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
open Alias29.U2752.Signer.Scan
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] Alias29.Contest.SaltWire.index

variable {entry s t : MachineState} {h : Hash} {mark : Mark} {inv : Invariant}
  {n k b : ℕ} {p : Place} {fs : Loop.History Place}

theorem progress.prepend {a c : ℕ} {r : Stage ⊕ Unit} (link : ExitLink image h s t a)
    (rest : progress entry h mark inv n k fs p t b r) (le : a + b ≤ c) :
    progress entry h mark inv n k fs p s c r := by
  cases r with
  | inr => exact link.success rest le
  | inl stage =>
    intro hn hk
    obtain ⟨u,y,e,live,log⟩ := rest hn hk
    exact ⟨u,y,(link.trans e).weaken le,live,log⟩

namespace TargetStages

def LowerPaths (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (v : MachineState) (b : ℕ) : Prop :=
  ∀ n k st s, Live' entry h mark inv (n+1) (k+1) st s →
    let a := answerAt entry h n
    let sa := saltAt entry h n
    ∀ p, selectPhys mark st.1 a = some p →
      HT3.Children s ∧ HT3.Table s ∧
      ∀ t, Paying s t (2^25 - (n+1)) a p → ∀ u w j c,
        Steps image t j c w → j ≤ 5833 → c ≤ 6058 → HT2Entry entry h st s u w n k a p →
        Reached h ((program v).S sa a) p ∧
        progress entry h mark inv n k st.1 p w b (evalWithAnswerFn h ((program v).visit sa a p))

theorem LowerPaths.paid {v : MachineState} {sk : SecretKey} {m : Message}
    (rest : LowerPaths entry h mark inv v b)
    (start : Started sk m h v) (record : Records inv) :
    PaidProgress entry h mark inv (visit sk m) (6222+b) := by
  intro n k st s live p sel
  obtain ⟨heap,table,lower⟩ := rest n k st s live p sel
  obtain ⟨t,front,pay⟩ := pay_link live record sel
  obtain ⟨u,w,j,c,run,hj,hc,hit⟩ := live.to_ht2 sel pay heap table
  obtain ⟨clean,paid⟩ := lower t pay u w j c run hj hc hit
  rw [start.visit_eq clean]
  exact progress.prepend (front.trans (ExitLink.steps run)) paid (by omega)

#print axioms progress.prepend
#print axioms LowerPaths.paid
end TargetStages
end
end Alias29.U2752.SignerLog.Scan
