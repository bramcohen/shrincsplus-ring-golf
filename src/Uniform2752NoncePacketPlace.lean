import Uniform2752NonceSnapshotLabels

/-! The middle decoder depends on only one active flag. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Alias29.Contest (extend)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
variable {V Ω C : Type} {D : Finset Query} {N : ℕ}
    (B : Draw Ω Empty V N D)
    (baseOf : Ω × Half × Half → C) (table : Ω × Half × Half → Tab D)
    (secret : C → SecretKey) (tr : Ω × Half × Half → Trial Empty)
open Uniform2754.Calls.Wire (Ring widen)
open Uniform2754.Compiler.Tape.ReaderService
open Physical (fits fits_unique ring_inj m_test nextSlot child Slot packed)
variable {p : P} {q : Query} {r : Ring} {d e : Menu V}

def packetPlace (q : Query) : P :=
  if h : ∃ p r, q = ringQuery r ∧ fits p r then h.choose else (0,0,0,0)

theorem packetPlace_eq (fit : fits p r) : packetPlace (ringQuery r) = p := by
  have h : ∃ z t, ringQuery r = ringQuery t ∧ fits z t := ⟨p,r,rfl,fit⟩
  rw [packetPlace,dif_pos h]
  obtain ⟨t,eq,ok⟩ := h.choose_spec
  have same := ring_inj eq
  subst t
  exact fits_unique ok fit

theorem kindAgree (active : ∀ z, z ≠ p → (d.active z ↔ e.active z))
    (ne : packetPlace (ringQuery r) ≠ p) :
    Physical.kind d.active r = Physical.kind e.active r := by
  have valid : Physical.valid d.active r ↔ Physical.valid e.active r := by
    apply exists_congr
    intro z
    by_cases fit : fits z r
    · exact and_congr_right fun _ => active z (by rwa [packetPlace_eq fit] at ne)
    · simp [fit]
  have unary : Physical.isUnary d.active r ↔ Physical.isUnary e.active r :=
    and_congr valid Iff.rfl
  have half : Physical.isHalf d.active r ↔ Physical.isHalf e.active r :=
    and_congr valid Iff.rfl
  simp only [Physical.kind,unary,half]

theorem middle_at (M : MData V) (ok : M.kind r = .unary ∨ M.kind r = .half) :
    M.decode (ringQuery r) = some r := by
  unfold MData.decode
  rw [dif_pos ⟨r,ok,rfl,(ringQuery_val r).symm⟩]
  congr 1
  generalize_proofs hx
  obtain ⟨_,_,hv⟩ := hx.choose_spec
  exact Ring.unique (hv.trans (ringQuery_val r))

theorem middle_forward (h g : Hash) (active : ∀ z, z ≠ p → (d.active z ↔ e.active z))
    (ne : packetPlace q ≠ p) (dc : (d.M h).decode q = some r) :
    (e.M g).decode q = some r := by
  have eq := (d.M h).dec_enc q r dc
  subst q
  apply middle_at
  have same : (d.M h).kind r = (e.M g).kind r := kindAgree active ne
  rw [← same]
  exact m_test _ dc

theorem middle_eq (h g : Hash) (active : ∀ z, z ≠ p → (d.active z ↔ e.active z))
    (ne : packetPlace q ≠ p) :
    (d.M h).decode q = (e.M g).decode q := by
  cases left : (d.M h).decode q with
  | some r => exact (middle_forward h g active ne left).symm
  | none =>
    cases right : (e.M g).decode q with
    | none => rfl
    | some r =>
      have bad := middle_forward g h (d := e) (e := d) (fun z n => (active z n).symm) ne right
      rw [left] at bad
      cases bad

#print axioms packetPlace_eq
#print axioms kindAgree
#print axioms middle_at
#print axioms middle_forward
#print axioms middle_eq
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
