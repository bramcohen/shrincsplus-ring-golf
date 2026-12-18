import RootEarlyBatch
import RootEarlyDraw
namespace Short2755.Primary.RootGame.Counter92
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 5000
attribute [local irreducible] Offer.pick Offer.attempt Offer.decode Offer.failure Offer.position Scan.gate acceptSplit
variable (F : Frozen) {a : Bad} (o : Ordinary F a)

def pass (d : Digest) := (Offer.pick F {} d).isSome

def decode (d : Digest) : P × Choice :=
  match Offer.pick F {} d with
  | none => default
  | some u => (locate (acceptSplit u).1,RootInput.unpack
      (Offer.owners (Offer.position (acceptSplit u).1)) (acceptSplit u).2)

theorem passNow (f : P → Choice → ℚ) :
    (fun d => if pass F d then f (decode F d).1 (decode F d).2 else 0) = now F {} f := by
  funext d
  unfold pass decode now
  cases Offer.pick F {} d <;> rfl

theorem passUnit :
    (fun d => if pass F d then (1:ℚ) else 0) = now F {} unitPay :=
  passNow F unitPay

include o in
theorem passPos : 0 < umean Digest (now F {} unitPay) := by
  rw [funext (nowEq o (CountCert.clean_empty a) unitPay)]
  simp only [show ({} : Offer.State).rej ≤ 25 by decide,if_true,gated,unitTarget,mul_one]
  exact mul_pos (by decide +kernel) (weightPos _)

def keepSet := univ.filter (fun d => pass F d = true)

include o in
theorem hasPass : Nonempty (keepSet F) := by
  by_contra h
  have z (d : Digest) : ¬pass F d = true :=
    fun e => h ⟨⟨d,mem_filter.mpr ⟨mem_univ _,e⟩⟩⟩
  have u := passPos F o
  rw [← passUnit] at u
  simp [z,umean] at u

def oracleAcc : ProbComp Bool := pass F <$> uniform Digest

def goodDigest (proof : Ordinary F a) : ProbComp Digest :=
  letI := hasPass F proof
  Subtype.val <$> uniform (keepSet F)

theorem goodGives : Gives (draw a) (goodDigest F o) (decode F) := by
  intro f hf
  letI := hasPass F o
  rw [goodDigest,expectedValue_map,uniformMean
    (fun x : keepSet F => f (decode F x.val).1 (decode F x.val).2) (fun _ => hf _ _)]
  rw [keepSet,filterMean (fun d => pass F d = true) (fun d => f (decode F d).1 (decode F d).2),
    passNow,passUnit,FitsCert.step o (CountCert.clean_empty a) f,
    mul_div_cancel_left₀ _ (passPos F o).ne']
  rfl

#print axioms goodGives
end
end Short2755.Primary.RootGame.Counter92
