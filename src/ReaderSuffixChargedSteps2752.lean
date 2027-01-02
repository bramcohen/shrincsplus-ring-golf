import ReaderInstalledLiveFees2752
import ReaderInstalledMessage2752
import ReaderUpperCells2752
import ReaderSuffixGridMass2752

/-! SuffixChargedSteps2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Short2755.Windows (floorQ)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Finset
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000


open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (actionTable2752 actionTable2752_valid)
open _root_.Alias29.U2752 (images2752 SignerLog legacy2752)
open _root_.Alias29.Contest (extend)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 35000

def isChargedSnap {sz : Sizes} {K : Type} : Snapshot sz K → Prop
  | some ((.ask q _, es), _) => frame q = none ∧ (q = starQuery ∨ cached q es = none)
  | _ => False

private theorem chargeFirst {sz : Sizes} {K : Type} {s : Snapshot sz K}
    (hf : First s) : isChargedSnap s := by
  rcases s with _ | ⟨⟨t, es⟩, rel⟩
  · exact False.elim hf
  cases t with
  | done _ => exact False.elim hf
  | sign _ _ => exact False.elim hf
  | ask q k => exact ⟨unframed hf.1, Or.inr hf.2⟩

private theorem offFrame {q : Query} (h : q.2.toNat % 256 ≠ 3) : frame q = none := by
  cases he : frame q with
  | none => rfl
  | some p =>
    rcases p with ⟨r, m⟩
    have eq := frame_eq.mp he
    subst q
    exact (h (msg_low m r)).elim

namespace LiveFees
variable {Ω V : Type} [Fintype Ω] {Q : ℕ} {D : Finset Query}
    (B : Draw Ω Empty V (Q - 6) D)
    (GD : GridData images2752.sizes Empty V {ω : Ω // B.usable ω})
    (ω : {ω : Ω // B.usable ω})

def chargedAt (i : Fin (Q - 6)) : Prop :=
  isChargedSnap (states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6) i)

theorem classified_charged
    (upper : ∀ q ∈ (GD.U ω).cells, frame q = none)
    (i : Fin (Q - 6)) (k : LiveKind) (hk : r6Kind B GD ω i.val = some k) :
    chargedAt B GD ω i := by
  have hit : ∀ q f es rel,
      Run ((schema (GD.Δ ω)).service (B.suffix ω)) (B.tree ω) (B.labels ω) i.val =
        ((Raw.ask q f, es), rel) → frame q = none →
      (q = starQuery ∨ cached q es = none) → chargedAt B GD ω i := by
    intro q f es rel run fr hc
    change isChargedSnap (some (Run ((schema (GD.Δ ω)).service (B.suffix ω))
      (B.tree ω) (B.labels ω) i.val))
    rw [run]
    exact ⟨fr, hc⟩
  simp only [r6Kind, dif_pos i.isLt] at hk
  split_ifs at hk with hfirst hstar hm hd hl hu
  · exact chargeFirst hfirst
  · obtain ⟨es, f, rel, run⟩ := hstar
    exact hit _ _ _ _ run (offFrame (by have := padQ_low; omega)) (Or.inl rfl)
  · obtain ⟨q, f, es, rel, r, run, miss, dec, _⟩ := hm
    refine hit _ _ _ _ run (offFrame ?_) (Or.inr miss)
    intro h
    rw [mdecode_none (GD.M ω) (q := q) (by omega)] at dec
    cases dec
  · obtain ⟨q, f, es, rel, c, μ, run, miss, dec, _⟩ := hd
    have byte := deep_low c
    rw [(deepAt_some (GD.Δ ω) dec).2.2] at byte
    exact hit _ _ _ _ run (offFrame (by omega)) (Or.inr miss)
  · obtain ⟨q, f, es, rel, r, run, miss, dec, _⟩ := Or.resolve_left hl hd
    refine hit _ _ _ _ run (offFrame ?_) (Or.inr miss)
    intro h
    rw [qdecode_none (GD.Q ω) (q := q) (by omega)] at dec
    cases dec
  · obtain ⟨q, f, es, rel, run, miss, mem, _⟩ := hu
    exact hit _ _ _ _ run (upper q mem) (Or.inr miss)
  · cases hk

theorem charged_bound (upper : ∀ q ∈ (GD.U ω).cells, frame q = none) :
    rowFee (r6Row B GD ω) (Q - 6) ≤
      ((univ.filter (chargedAt B GD ω)).card : ℚ) * floorQ := by
  unfold rowFee
  rw [← Fin.sum_univ_eq_sum_range]
  have eq : ((univ.filter (chargedAt B GD ω)).card : ℚ) * floorQ =
      ∑ i : Fin (Q - 6), if chargedAt B GD ω i then floorQ else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [eq]
  refine sum_le_sum fun i _ => ?_
  cases hk : r6Kind B GD ω i.val with
  | none =>
    have z : (actionTable2752 0).fee = 0 := by rfl
    simp only [r6Row, hk, z]
    split
    · exact (show 0 ≤ floorQ from (actionTable2752_valid 6).1)
    · exact le_rfl
  | some k =>
    rw [if_pos (classified_charged B GD ω upper i k hk), r6_kind_row B GD ω i.val i.isLt k hk]
    have ticks : (actionTable2752 k.row).k = 1 := by cases k <;> rfl
    have h := (actionTable2752_valid k.row).2.1
    rw [ticks, Nat.cast_one, one_mul] at h
    exact h
end LiveFees

open _root_.Uniform2752.Reader.ConcretePopulation (ConcretePopulationSpec)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Alias29.U2754.Images (RawTable Bank)
open _root_.Alias29.U2752 (SignerLog legacy2752)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (PhysicalTag)
open PopulationScope SignedRow
variable {a : Adversary SignerLog.sub.sizes} {Q : ℕ}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}
  {sel : (forwardLeaves (domain a Q) (bank a Q)
      (paidBase (bank a Q) input)).2.2.LiveLeaf
    (fun k => usable (productFail (L2752 (domain a Q))
      (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw}
  {panels : (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B →
    PhysicalTag SignerLog.sub.sizes Empty}
  (S : ConcretePopulationSpec a Q input sel panels)

attribute [local irreducible] Bank.book

def installedChargedAsks (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) :
    Finset (Fin (Q - 6)) :=
  letI := S.memberTab
  let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
  univ.filter (LiveFees.chargedAt S.B GD ω)

theorem installed_rowFee_le_chargedCount
    (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) :
    letI := S.memberTab
    let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
    rowFee (LiveFees.r6Row S.B GD ω) (Q - 6) ≤
      ((installedChargedAsks S ω).card : ℚ) * floorQ := by
  intro inst GD
  letI := S.memberTab
  refine LiveFees.charged_bound S.B GD ω ?_
  intro q mem
  let u := indexAt S.rows Q (sites a Q) S.back ω
  let h := extend (domain a Q) ∅ (MemberTab.tab u)
  let d := (compiled S.rows Q u).menu
  have eq : GD.U ω = d.upper h :=
    (gateFields S.rows Q (sites a Q) S.back ω 0 0).2.2
  rw [eq] at mem
  have byte := Physical.upper_low (Physical.actualUpper d.keep) (d.rawUpper h) q mem
  exact offFrame (by omega)

#print axioms LiveFees.classified_charged
#print axioms LiveFees.charged_bound
#print axioms installed_rowFee_le_chargedCount
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
