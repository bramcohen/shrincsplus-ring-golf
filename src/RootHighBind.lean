import RootHighReal
import HighPayload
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
local notation "c" => sharedCount ν a F o w (2^26) q A D oth adv
local notation "π" => observe w (2^26) q A D oth adv (fun k => Counter92.decode (F k))
local notation "xs" => Assemble.pull (score (layout ν a)) π
local notation "I" => Index92 a F o w q oth adv

def weightedHigh := highScore a F o w q oth adv
  (fun _ p => HighTail.excess (cls p))

def charge (fire : I → ℚ) (i : I) :=
  acc * weightedHigh a F o w q oth adv i + fire i

omit [Fintype K] [Fintype Msg] in
theorem nonneg (fire : I → ℚ) (nn : ∀ i, 0 ≤ fire i) (i : I) :
    0 ≤ charge a F o w q oth adv fire i := by
  apply add_nonneg _ (nn i)
  apply mul_nonneg (show 0 ≤ acc by decide +kernel)
  exact sum_nonneg fun p _ => mul_nonneg ((draw (a i.1)).pos p) (HighTail.positive _ _)

theorem priceHigh (hw : w ∈ tightTable) (test : HighTail.finite)
    (fire : I → ℚ) (hf : (μ).ev fire ≤ Cap.F w) :
    (μ).ev (charge a F o w q oth adv fire) ≤ acc*Cap.U w + Cap.F w :=
  highFire ν a F o w q oth adv (fun _ p => HighTail.excess (cls p)) hw
    (fun _ _ => HighTail.positive _) (fun _ _ _ => HighTail.sufficient test _) fire hf

theorem withHigh (hw : w ∈ tightTable) (test : HighTail.finite) (p : ℚ) (z : Row → ℚ)
    (fire : I → ℚ) (hn : ∀ i, 0 ≤ fire i) (hf : (μ).ev fire ≤ Cap.F w)
    (hz : 0 ≤ z w) (d : Costs μ)
    (α : Law I) (y : I → ℕ) (g : I → ℕ → Fin 5 → ℚ) (r : I → ℚ)
    (nn : ∀ i u j, 0 ≤ g i u j)
    (pay : p ≤ α.ev (fun i => uniform (y i) (g i)))
    (loss : α.ev (fun i => rectangle (g i)) ≤ (μ).ev (fun i => rectangle (g i) + 2*d.dead i))
    (cap : ∀ i, rectangle (g i) + 2*d.dead i ≤ upper (trial xs (z w)
      (charge a F o w q oth adv fire) hz (nonneg a F o w q oth adv fire hn) c d) w r i)
    (tail : (μ).ev r ≤ leftOver q)
    (rem : both w spill + 251/1000 + (μ).ev (difference xs d.early) ≤
      694/1000*(w.second*scale^2)) :
    represented q p z w :=
  close92 ν a F o w q oth adv p z _ hz (nonneg a F o w q oth adv fire hn)
    d α y g r nn pay loss cap tail (priceHigh ν a F o w q oth adv hw test fire hf) rem
#print axioms withHigh
end
end Short2755.Primary.RootGame.CellChoice.Build
