import RootEarlyClose
import RootHighTape
import HighTerm
namespace Short2755.Primary.RootGame.CellChoice.Build
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track
open Alt131.Bucket Distinct ShrincsGolfCandidate.CodeW Placement.Decode
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv)
open Counter92 (shared sharedCount sharedScan observe goodDigest goodGives Salt)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

variable {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (ν : Law K) (a : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (a k))
    (w : Row) (q : ℕ) (oth : K → ProbComp Bool) (adv : K → Adv Salt Msg Digest)

local notation "A" => (fun k => Counter92.oracleAcc (F k))
local notation "D" => (fun k => goodDigest (F k) (o k))
local notation "μ" => shared ν a F o w (2^26) q A D oth adv
local notation "I" => Index92 a F o w q oth adv

variable (f : K → P → List Choice → ℚ)

def highScore (i : I) : ℚ :=
  HighTail.weighted (a i.1) (f i.1)
    (fun p => Counter92.atPosition ((D) i.1) (Counter92.decode (F i.1)) p
      (2^26) ((A) i.1) (oth i.1) (adv i.1) q (2^40) w.cap) i.2

theorem highMean (hw : w ∈ tightTable) (nn : ∀ k p H, 0 ≤ f k p H)
    (payload : ∀ k, ∀ p ∈ live (a k), ∀ n, HighTail.hits (f k p) n [] ≤
      HighTail.bound (cls p) n) :
    (μ).ev (highScore a F o w q oth adv f) ≤ Cap.U w := by
  rw [Counter92.shared,jointLaw.ev]
  refine (RootGame.mono _ (g:=fun _ => Cap.U w) ?_).trans_eq (RootGame.const _ _)
  intro k
  exact HighTail.folded (a k) (f k)
    (fun p => Counter92.atPosition ((D) k) (Counter92.decode (F k)) p
      (2^26) ((A) k) (oth k) (adv k) q (2^40) w.cap)
    w hw _ (fun p => Counter92.bucketPrice (draw (a k)) ((D) k) (Counter92.decode (F k)) p
      (2^26) ((A) k) (oth k) (adv k) q (2^40) w.cap
      (goodGives (F k) (o k)) (f k p) (nn k p)) (payload k)

theorem highFire (hw : w ∈ tightTable) (nn : ∀ k p H, 0 ≤ f k p H)
    (payload : ∀ k, ∀ p ∈ live (a k), ∀ n, HighTail.hits (f k p) n [] ≤
      HighTail.bound (cls p) n)
    (fire : I → ℚ) (hf : (μ).ev fire ≤ Cap.F w) :
    (μ).ev (fun i => acc * highScore a F o w q oth adv f i + fire i) ≤
      acc*Cap.U w + Cap.F w := by
  rw [RootGame.add,RootGame.mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (highMean ν a F o w q oth adv f hw nn payload)
    (by decide +kernel)) hf
#print axioms highFire
end
end Short2755.Primary.RootGame.CellChoice.Build
