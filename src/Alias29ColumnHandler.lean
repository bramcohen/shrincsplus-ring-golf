import Alias29ColumnMeter
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
abbrev Log := SigningLog candidate.sizes
variable (h : Hash) (tp : Coins) (sk : SecretKey) {α β : Type}
def handler := QueryImpl.ofLift World (WriterT Log (OracleComp World)) +
  signingOracle (machinePrograms candidate) sk
def answerAt (m : Message) := evalWithAnswerFn h (machinePrograms candidate .sign (sk,m))
def usedAt (m : Message) := calls h (machinePrograms candidate .sign (sk,m))
def respond (u i : ℕ) (q : FSpec.Domain) : (FSpec.Range q × Log) × ℕ × ℕ :=
  match q with
  | .inl (.inl n) => ((coin tp i n,[]),u,i+1)
  | .inl (.inr j) => ((h j,[]),u+1,i)
  | .inr m => ((answerAt h sk m,[⟨m,answerAt h sk m⟩]),u+usedAt h sk m,i)

theorem respond_eq (u i : ℕ) (q : FSpec.Domain) :
    meter h tp ((handler sk q).run) u i = respond h tp sk u i q := by
  cases q with
  | inl q => cases q <;> rfl
  | inr m =>
    change meter h tp ((signingOracle (machinePrograms candidate) sk m).run) u i = _
    rw [signingOracle_run,meter_bind,meter_hash]
    rfl

def scripted : OracleComp FSpec α → ℕ → ℕ → (α × Log) × ℕ × ℕ :=
  OracleComp.construct (fun a u i => ((a,[]),u,i)) fun q _ next u i =>
    let r := respond h tp sk u i q
    let v := next r.1.1 r.2.1 r.2.2
    ((v.1.1,r.1.2 ++ v.1.2),v.2)

theorem scripted_eq (p : OracleComp FSpec α) (u i : ℕ) :
    meter h tp ((simulateQ (handler sk) p).run) u i = scripted h tp sk p u i := by
  induction p using OracleComp.inductionOn generalizing u i with
  | pure => rfl
  | query_bind q k ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,WriterT.run_bind,map_eq_pure_bind,
      meter_bind,respond_eq,ih]
    rfl
#print axioms scripted_eq
end
end Short2755.Primary.RootGame.Alias29.External.Projection
