import Uniform2752CoupledGate

/-! Quarter pairs, Uniform2754WorkerThreePhysicalMenu.md §4.1, as a gated `Family`.

A cell is a `Wire.Ring` packet with `isQ` (a quarter pair in the 4n sites, any nonce, also on
inactive blocks).  `zeros r` gives its two required row-two zero locations, left then right.
`zavail` (row-two zero availability, the closure C) and the actual zeros `Z` are parameters.  A
cell is prescribed when its operands are the two actual zeros and its nonce is prescribed at its
site (`pnonce`); its word is `W r`.

The rule: if either zero is unavailable, `none` (tape word), without inspecting the packet.
Otherwise the prescribed word at a prescribed cell, and `none` at any other.  The test `Hit` is
§4.1's required input event: the operand on the first missing side, left to right, equals the
actual zero.

Both family laws are proved here (`quarter`).  Nothing is assumed beyond the parameters, whose
intended values are those of Physical menu §§2–3.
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

/-- The data of the quarter family. -/
structure QData where
  isQ : Ring → Prop
  zeros : Ring → Loc × Loc
  Z : Loc → Lab
  pnonce : Ring → Prop
  W : Ring → BitVec 256

variable (Q : QData) (zavail : History sz → Loc → Bool)

def QData.Presc (r : Ring) : Prop := r.x = Q.Z (Q.zeros r).1 ∧ r.y = Q.Z (Q.zeros r).2 ∧ Q.pnonce r

def QData.ans (es : History sz) (r : Ring) : Option (BitVec 256) :=
  @ite _ (zavail es (Q.zeros r).1 = true ∧ zavail es (Q.zeros r).2 = true) (Classical.propDecidable _)
    (@ite _ (Q.Presc r) (Classical.propDecidable _) (some (Q.W r)) none) none

/-- The §4.1 input event: the operand on the first missing side equals the actual zero. -/
def QData.Hit (es : History sz) (r : Ring) : Prop :=
  (zavail es (Q.zeros r).1 = false ∧ r.x = Q.Z (Q.zeros r).1) ∨
    (zavail es (Q.zeros r).1 = true ∧ zavail es (Q.zeros r).2 = false ∧ r.y = Q.Z (Q.zeros r).2)

/-- Select the first missing quarter input and its submitted operand. -/
def QData.request (es : History sz) (r : Ring) : Option (Loc × Lab) :=
  if zavail es (Q.zeros r).1 = true then
    if zavail es (Q.zeros r).2 = true then none else some ((Q.zeros r).2, r.y)
  else some ((Q.zeros r).1, r.x)

theorem QData.request_unavailable {es : History sz} {r : Ring} {l : Loc} {y : Lab}
    (request : Q.request zavail es r = some (l, y)) : zavail es l = false := by
  unfold QData.request at request
  split at request
  · split at request
    · cases request
    · next absent =>
      cases request
      exact Bool.eq_false_iff.mpr absent
  · next absent =>
    cases request
    exact Bool.eq_false_iff.mpr absent

theorem QData.hit_iff_request (es : History sz) (r : Ring) :
    Q.Hit zavail es r ↔ ∃ l, Q.request zavail es r = some (l, Q.Z l) := by
  unfold QData.Hit
  constructor
  · rintro (⟨left, eq⟩ | ⟨left, right, eq⟩)
    · exact ⟨(Q.zeros r).1, by simp [QData.request, left, eq]⟩
    · exact ⟨(Q.zeros r).2, by simp [QData.request, left, right, eq]⟩
  · rintro ⟨l, h⟩
    by_cases left : zavail es (Q.zeros r).1 = true
    · by_cases right : zavail es (Q.zeros r).2 = true
      · simp [QData.request, left, right] at h
      · rw [QData.request, if_pos left, if_neg right] at h
        obtain ⟨rfl, eq⟩ := Prod.mk.inj (Option.some.inj h)
        exact .inr ⟨left, Bool.eq_false_iff.mpr right, eq⟩
    · rw [QData.request, if_neg left] at h
      obtain ⟨rfl, eq⟩ := Prod.mk.inj (Option.some.inj h)
      exact .inl ⟨Bool.eq_false_iff.mpr left, eq⟩

def QData.decode (q : Query) : Option Ring :=
  @dite _ (∃ r : Ring, Q.isQ r ∧ q.1 = 0 ∧ r.packet = q.2.toNat) (Classical.propDecidable _)
    (fun h => some h.choose) (fun _ => none)

def ringQuery (r : Ring) : Query := ⟨0, BitVec.ofNat _ r.packet⟩

theorem QData.dec_enc (q : Query) (r : Ring) (e : Q.decode q = some r) : q = ringQuery r := by
  unfold QData.decode at e
  split at e
  · next h =>
    cases e
    obtain ⟨-, h0, hv⟩ := h.choose_spec
    exact query_eq h0 (Ring.bound _) hv
  · cases e

instance : Finite Ring := by
  have e : Function.Injective (fun r : Ring => (⟨r.packet, Ring.bound r⟩ : Fin (2^512))) :=
    fun a b h => Ring.unique (congrArg Fin.val h)
  exact Finite.of_injective _ e

/-- The quarter family. -/
def quarter : Family sz K where
  C := Ring
  fin := inferInstance
  decode := Q.decode
  enc := ringQuery
  dec_enc := Q.dec_enc
  Presc := Q.Presc
  word := Q.W
  ans es r _ := Q.ans zavail es r
  Hit es r _ := Q.Hit zavail es r
  free_law es r _ np := by
    unfold QData.ans
    rw [if_neg np]
    exact ite_self _
  presc_law es r _ ps a := by
    unfold QData.ans at a
    obtain ⟨hx, hy, hn⟩ := ps
    unfold QData.Hit
    by_cases l : zavail es (Q.zeros r).1 = true
    · by_cases rr : zavail es (Q.zeros r).2 = true
      · rw [if_pos ⟨l, rr⟩, if_pos ⟨hx, hy, hn⟩] at a
        exact absurd rfl a
      · exact .inr ⟨l, by simpa using rr, hy⟩
    · exact .inl ⟨by simpa using l, hx⟩

#print axioms QData.hit_iff_request
#print axioms QData.request_unavailable
#print axioms quarter
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
