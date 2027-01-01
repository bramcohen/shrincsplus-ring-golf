import Uniform2752ReaderLog
import Uniform2752ReaderRecord
import Uniform2752ReaderRowsLog

/-! Convert the failure-log reader to the key-record interface once
the two submissions agree. Equality of buffer sizes alone does not
justify reusing a signing experiment. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open _root_.Alias29.U2752
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reuse.Mask
open ShrincsGolf (Adversary SecretKey Submission)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 10000

private theorem transportProgram {x y : Submission} (h : x = y)
    (a : Adversary x.sizes) (Q : ℕ) :
    let b := cast (congrArg (fun z : Submission => Adversary z.sizes) h) a
    InstallGame.domain (machinePrograms x) a = InstallGame.domain (machinePrograms y) b ∧
    Pr[fun (won, calls) => won = true ∧ calls ≤ Q | x.securityExperiment a] =
      Pr[fun t => t.1 = true ∧ t.2 ≤ Q | y.securityExperiment b] := by
  subst y
  have event : (fun (won, calls) => won = true ∧ calls ≤ Q) =
      (fun t : Bool × ℕ => t.1 = true ∧ t.2 ≤ Q) := by
    funext t
    cases t
    rfl
  dsimp only
  refine ⟨rfl,?_⟩
  rw [event] <;> rfl

def LogReader.ofRecord {a : Adversary images2752.sizes} {Q : ℕ} (r : LogReader a Q)
    {K : Type} (κ : SecretKey → K) (f : RowFactors (D := r.Dm) κ r.Ut r.Us r.Ub r.Uo)
    (same : images2752 = SignerLog.sub) : Reader2752 a Q where
  Dm := r.Dm
  hDm := by
    have e : InstallGame.domain (machinePrograms images2752) a =
        InstallGame.domain (machinePrograms SignerLog.sub) a := (transportProgram same a Q).1
    unfold runDomain2752
    rw [e]
    exact r.hDm
  K := K
  keyRec := κ
  Ut k := r.Ut referenceTable (f.rep k)
  Us k := r.Us referenceTable (f.rep k)
  Ub k := r.Ub referenceTable (f.rep k)
  Uo k := r.Uo referenceTable (f.rep k)
  ft k := r.ft referenceTable (f.rep k)
  fs k := r.fs referenceTable (f.rep k)
  fb k := r.fb referenceTable (f.rep k)
  fo k := r.fo referenceTable (f.rep k)
  rows := by
    rw [← f.top, ← f.suffix, ← f.branch, ← f.owner]
    exact r.rows
  Bx := FineRecord r.Dm K
  recMap := fineMap r.Dm κ
  Msg := r.Msg
  C := r.C
  fMsg := r.fMsg
  dMsg := r.dMsg
  fC := r.fC
  coin := r.coin
  v := r.v
  adv := r.adv
  amount := r.amount
  cmp := by
    unfold W2752rec
    rw [← f.top, ← f.suffix, ← f.branch, ← f.owner]
    exact r.cmp
  top := by
    have e : win a Q = logWin a Q := (transportProgram same a Q).2
    exact e.le.trans r.top

/-- **R.7 (`1.1.1.10`)**: `Ut₀`, `Us₀`, `Ub₀`, `Uo₀` are independent of the raw table and
secret key, so `RowFactors` holds unconditionally for any key-record map `κ : SecretKey → K`. -/
def reader_factors {D : Finset ShrincsGolf.Query}
    (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (C : _root_.Uniform2752.Reuse.Mask.LogRows.Calls D)
    {K : Type} (κ : SecretKey → K) :
    RowFactors (D := D) κ
      (fun _ _ => _root_.Uniform2752.Reuse.Mask.LogRows.Ut₀ hb C)
      (fun _ _ => _root_.Uniform2752.Reuse.Mask.LogRows.Us₀ hb C)
      (fun _ _ => _root_.Uniform2752.Reuse.Mask.LogRows.Ub₀ hb C)
      (fun _ _ => _root_.Uniform2752.Reuse.Mask.LogRows.Uo₀ hb C) :=
  ⟨fun _ => 0, rfl, rfl, rfl, rfl⟩

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
