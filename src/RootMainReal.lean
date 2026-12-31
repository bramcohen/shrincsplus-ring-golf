import RootPrefixWindow
import RootMainDetached
import PrefixFlat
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
local notation "T₀" => (fun k => Counter92.tapeSample (2^26) ((A) k) ((D) k)
  (oth k) (adv k) q (2^40) w.cap)
local notation "H" => charge a F o w q oth adv (fun _ => 0)
local notation "hn" => nonneg a F o w q oth adv (fun _ => 0) (fun _ => le_rfl)

def measured (i : I) :=
  Counter92.rawOn (F i.1) (o i.1) (oth i.1) (adv i.1) q (2^40) w.cap i.2

def pureCost : Costs μ where
  weak _ := 0
  dead _ := 0
  early := PrefixMean.share c (flag a F o w q oth adv)
  weakMean := by rw [RootGame.const]; decide +kernel
  deadMean := by rw [RootGame.const]; decide +kernel

local notation "d₀" => pureCost ν a F o w q oth adv
theorem mainPoint (z : ℚ) (hz : 0 ≤ z) (i : I) :
    measured a F o w q oth adv i ≤ upper (trial xs z H hz hn c d₀) w (fun _ => 0) i := by
  let t := ((T₀) i.1).out i.2
  let raw := t.1 ++ t.2.1
  have h := Counter92.absorb (F i.1) (a i.1) raw xs z H i hz (hn i) (fun j => rfl)
    (by
      rw [←show acc = Alt131.acc by decide +kernel]
      unfold charge
      rw [add_zero]
      exact le_rfl)
  exact Prefix.covered (trial xs z H hz hn c d₀) w i _
    (Counter92.rateBounds _ _ _).1 h rfl rfl
    (Counter92.leaveNN (Counter92.physical (Counter92.decode (F i.1))) q w.cap
      t.1 t.2.1 t.2.2.core.early.length)

theorem measuredInputs (hw : w ∈ tightTable) (p : ℚ) (z : Row → ℚ) (hz : 0 ≤ z w)
    (hp : p ≤ (μ).ev (measured a F o w q oth adv)) :
    prefixInputs ν a F o w q oth adv p z hz := by
  let m := measured a F o w q oth adv
  refine ⟨fun _ => 0,fun _ => le_rfl,d₀,μ,fun _ => 0,fun i _ _ => m i,
    fun _ => 0,?_,Or.inr rfl,?_,?_,?_,?_,?_⟩
  · rw [RootGame.const]
    simp [tightTable] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · intro i _ _
    exact Counter92.rawPos (F i.1) (a:=a i.1) q w.cap _ _ _
  · exact hp.trans (RootGame.mono _ (fun i => (Prefix.flat (m i)).1.ge))
  · apply RootGame.mono
    intro i
    exact le_add_of_nonneg_right (by change (0:ℚ) ≤ 2*0; norm_num)
  · intro i
    rw [(Prefix.flat (m i)).2]
    change m i + 2*0 ≤ _
    rw [mul_zero,add_zero]
    exact mainPoint ν a F o w q oth adv _ hz i
  · rw [RootGame.const]
    have h : 0 ≤ half131 := by decide +kernel
    unfold leftOver
    positivity
#print axioms measuredInputs
end
end Short2755.Primary.RootGame.CellChoice.Build
