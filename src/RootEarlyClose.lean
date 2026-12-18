import RootEarlyShared
import RootEarlyRaw
import BuildClose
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

theorem scan92 : Assemble.scanMarginal (CountCert.scans ν a F o) w μ π :=
  sharedScan ν a F o w (2^26) q A D oth adv _ (fun k => goodGives (F k) (o k))

abbrev Index92 := Σ k, (Counter92.tapeSample (2^26) (Counter92.oracleAcc (F k))
    (goodDigest (F k) (o k)) (oth k) (adv k) q (2^40) w.cap).I
local notation "I" => Index92 a F o w q oth adv

theorem close92 (p : ℚ) (z : Row → ℚ)
    (other : I → ℚ) (hz : 0 ≤ z w) (ho : ∀ i, 0 ≤ other i)
    (d : Costs μ)
    (α : Law I) (y : I → ℕ) (g : I → ℕ → Fin 5 → ℚ) (r : I → ℚ)
    (nn : ∀ i u j, 0 ≤ g i u j)
    (pay : p ≤ α.ev (fun i => uniform (y i) (g i)))
    (loss : α.ev (fun i => rectangle (g i)) ≤ (μ).ev (fun i => rectangle (g i) + 2*d.dead i))
    (cap : ∀ i, rectangle (g i) + 2*d.dead i ≤ upper (trial xs (z w) other hz ho c d) w r i)
    (tail : (μ).ev r ≤ leftOver q)
    (high : (μ).ev other ≤ acc*Cap.U w + Cap.F w)
    (rem : both w spill + 251/1000 + (μ).ev (difference xs d.early) ≤
      694/1000*(w.second*scale^2)) :
    represented q p z w := by
  have rem' := close xs (z w) other hz ho c d w p α y g r nn pay loss cap tail high rem
  exact ⟨K,I,inferInstance,inferInstance,ν,a,F,o,trial xs (z w) other hz ho c d,π,
    other,difference xs d.early,scan92 ν a F o w q oth adv,rem',c,rfl⟩

#print axioms scan92
#print axioms close92
end
end Short2755.Primary.RootGame.CellChoice.Build
