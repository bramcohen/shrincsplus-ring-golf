import ReaderGrid2752

/-! ReaderLiveCounts2752 §1. Separate the physical request from success. -/
set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Alias29.U2752.Coupled (Adaptive destFull dest_fresh dest_same Cells exchange sum_transfer)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (ActionRate actionTable2752 actionTable2752_valid)
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg words)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal
open Channel.Live

open _root_.Alias29.Contest
open Alias29.U2752.PlayerPath (hits hitPairs pair_count)




variable {sz : Sizes} {K : Type}

section hits
variable (Δ : Deep sz K) (x : K × Coord → Label) {n : ℕ} (t : Raw sz Bool) (d : Tp n)

variable (Q : QData) (zavail : History sz → Loc → Bool)

/-- The operand on the first unavailable side. No equality or nonce test. -/
def dqRead (i : ℕ) (slot : Loc ⊕ Loc) (v : Lab) : Prop :=
  ∃ (q : Query) (k : BitVec 256 → Raw sz Bool) (es : History sz) (rel : K × Coord → Bool),
    Run ((schema Δ).service d) t x i = ((Raw.ask q k, es), rel) ∧ cached q es = none ∧
      match slot with
      | .inl μ => ∃ c, deepAt Δ q = some c ∧ miss Δ es c = some (μ,v)
      | .inr μ => ∃ r, Q.decode q = some r ∧
          ((zavail es (Q.zeros r).1 = false ∧ (Q.zeros r).1 = μ ∧ r.x = v) ∨
           (zavail es (Q.zeros r).1 = true ∧ zavail es (Q.zeros r).2 = false ∧
             (Q.zeros r).2 = μ ∧ r.y = v))

def dqTarget : Loc ⊕ Loc → Lab := Sum.elim Δ.U Q.Z

theorem hitDQ_read (i : ℕ) :
    HitDQ Δ x t d Q zavail i ↔
      ∃ slot, dqRead Δ x t d Q zavail i slot (dqTarget Δ Q slot) := by
  constructor
  · rintro (⟨q,k,es,rel,c,μ,run,fresh,dec,missed⟩ | ⟨q,k,es,rel,r,run,fresh,dec,hit⟩)
    · exact ⟨.inl μ,q,k,es,rel,run,fresh,c,dec,missed⟩
    · rcases hit with ⟨left,eq⟩ | ⟨left,right,eq⟩
      · exact ⟨.inr (Q.zeros r).1,q,k,es,rel,run,fresh,r,dec,Or.inl ⟨left,rfl,eq⟩⟩
      · exact ⟨.inr (Q.zeros r).2,q,k,es,rel,run,fresh,r,dec,Or.inr ⟨left,right,rfl,eq⟩⟩
  · rintro ⟨slot,q,k,es,rel,run,fresh,read⟩
    cases slot with
    | inl μ =>
      obtain ⟨c,dec,missed⟩ := read
      exact Or.inl ⟨q,k,es,rel,c,μ,run,fresh,dec,missed⟩
    | inr μ =>
      obtain ⟨r,dec,side⟩ := read
      refine Or.inr ⟨q,k,es,rel,r,run,fresh,dec,?_⟩
      rcases side with ⟨left,rfl,eq⟩ | ⟨left,right,rfl,eq⟩
      · exact Or.inl ⟨left,eq⟩
      · exact Or.inr ⟨left,right,eq⟩

variable (U : UData sz)

/-- A chain request before consulting the live label. -/
def upperRead (i : ℕ) (q : Query) : Prop :=
  ∃ (k : BitVec 256 → Raw sz Bool) (es : History sz) (rel : K × Coord → Bool),
    Run ((schema Δ).service d) t x i = ((Raw.ask q k, es), rel) ∧ cached q es = none ∧
      q ∈ U.cells ∧ U.chain q ∧ U.uavail es q = false

theorem hitUp_read (i : ℕ) :
    HitUp Δ x t d U i ↔ ∃ q, upperRead Δ x t d U i q ∧ U.liveOp q = U.liveLab q := by
  constructor
  · rintro ⟨q,k,es,rel,run,fresh,cell,chain,unavailable,eq⟩
    exact ⟨q,⟨k,es,rel,run,fresh,cell,chain,unavailable⟩,eq⟩
  · rintro ⟨q,⟨k,es,rel,run,fresh,cell,chain,unavailable⟩,eq⟩
    exact ⟨q,k,es,rel,run,fresh,cell,chain,unavailable,eq⟩

#print axioms hitDQ_read
#print axioms hitUp_read
end hits
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
