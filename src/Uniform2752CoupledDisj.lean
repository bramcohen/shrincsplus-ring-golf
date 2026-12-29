import Uniform2752CoupledRest

/-! `GateDisj` for the assembled service, from the packet fields.

* A deep cell has low byte 231 and row field (bits 90 up, six bits) in 2..45
  (`deep_low`, `deep_row`).  A ring packet has low byte 231 and row field 0 or 1
  (`ring_low`, `ring_row`).  The forms have low byte 2 (salt), 1 (coefficients), or 231 with row
  field 45 (bottom seed).
* `Shape q`: `q` is longer than one block, or its low byte is not 1, 2 or 231, or its low byte is
  231 with row field at most 1.  `shape_disj`: a query of this shape is neither a deep cell nor
  a form.  `ring_shape`: every ring packet query has this shape.
* `gate_disj3`: `GateDisj` for `fams3`, given `RecShape` (every §4.3 cell has this shape).

Assumption left: `RecShape`, a check on the §4.3 cell set.  Owner tips and joins (kinds 5 and 6)
have low byte 0, HT0 draws low byte 4, and other ring packets row 0 or 1.
-/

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

open Uniform2754.Calls.Wire (Ring)

theorem ring_low (r : Ring) : r.packet % 256 = 231 := by
  unfold Ring.packet Ring.serial
  omega

theorem ring_row (r : Ring) : (r.packet / 2^90) % 64 = r.row.val := by
  have := r.row.isLt
  have := r.p.isLt
  have := r.site.isLt
  have := r.degree.isLt
  have := r.nonce.isLt
  unfold Ring.packet Ring.serial
  omega

theorem deep_low (c : DCell) : cellVal c % 256 = 231 := by
  unfold cellVal
  rw [Bottom.test_layout]
  omega

theorem deep_row (c : DCell) : 2 ≤ (cellVal c / 2^90) % 64 := by
  unfold cellVal
  rw [Bottom.row_field]
  exact c.1.2.1.property.1

/-- Queries that are neither deep cells nor forms. -/
def Shape (q : Query) : Prop :=
  q.1 ≠ 0 ∨ (q.2.toNat % 256 ≠ 1 ∧ q.2.toNat % 256 ≠ 2 ∧ q.2.toNat % 256 ≠ 231) ∨
    (q.2.toNat % 256 = 231 ∧ (q.2.toNat / 2^90) % 64 ≤ 1)

theorem shape_disj (Δ : Deep sz K) {q : Query} (sh : Shape q) : deepAt Δ q = none ∧ ¬ Form q := by
  constructor
  · cases e : deepAt Δ q with
    | none => rfl
    | some c =>
      exfalso
      obtain ⟨-, h0, hv⟩ := deepAt_some Δ e
      have l := deep_low c
      have rw' := deep_row c
      rw [hv] at l rw'
      rcases sh with s | ⟨-, -, s⟩ | ⟨-, s⟩
      · exact s h0
      · exact s l
      · omega
  · rintro (⟨h0, s, -⟩ | ⟨h0, s, -⟩ | b)
    · have : q.2.toNat % 256 = 2 := by
        have := Nat.mod_mod_of_dvd q.2.toNat (show 256 ∣ 2^64 by norm_num)
        omega
      rcases sh with s' | ⟨-, s', -⟩ | ⟨s', -⟩
      · exact s' h0
      · exact s' this
      · omega
    · rcases sh with s' | ⟨s', -, -⟩ | ⟨s', -⟩
      · exact s' h0
      · exact s' s
      · omega
    · have l := bottom_low q b
      obtain ⟨h0, p, i, x', y', e⟩ := b
      have rf := Bottom.row_field p Bottom.row45 i ⟨35, by decide⟩ x' y'
      rw [e] at rf
      rcases sh with s' | ⟨-, -, s'⟩ | ⟨-, s'⟩
      · exact s' h0
      · exact s' l
      · have : Bottom.row45.val = 45 := rfl
        omega

theorem ring_shape (r : Ring) : Shape (ringQuery r) := by
  right; right
  have e : (ringQuery r).2.toNat = r.packet := by
    show (BitVec.ofNat _ r.packet).toNat = r.packet
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Ring.bound r)
      (by rw [show (ringQuery r).fst = 0 from rfl]))
  rw [e]
  have := ring_row r
  have := r.row.isLt
  exact ⟨ring_low r, by omega⟩

/-- **Named assumption.**  Every §4.3 cell has the shape of a non-deep, non-form query. -/
def RecShape (R : RData) : Prop := ∀ q ∈ R.cells, Shape q

variable {V : Type} (R : RData) (Q : QData) (zavail : History sz → Loc → Bool) (M : MData V)
  (hid : History sz → V → Prop) (vs : VarSel M) (fi : FixedIn M) (vo : ValOut M) (un : UniqueM M)
  (Δ : Deep sz K)

theorem gate_disj3 (rs : RecShape R) :
    GateDisj (fams3 (K := K) R Q zavail M hid vs fi vo un) Δ := by
  intro q s e
  apply shape_disj Δ
  obtain ⟨kk, c⟩ := s
  have dc := gateAt_some _ e
  simp only at dc
  match kk, c, dc with
  | ⟨0, _⟩, c, dc => rw [Q.dec_enc q c dc]; exact ring_shape c
  | ⟨1, _⟩, c, dc => rw [M.dec_enc q c dc]; exact ring_shape c
  | ⟨2, _⟩, c, dc =>
    have m : q ∈ R.cells := by
      change (@dite _ (q ∈ R.cells) (Classical.propDecidable _) (fun h => some ⟨q, h⟩)
        (fun _ => none)) = some c at dc
      split at dc
      · next h => exact h
      · cases dc
    exact rs q m

#print axioms shape_disj
#print axioms gate_disj3
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
