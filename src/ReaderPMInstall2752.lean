import ReaderPMTuple2752
import Uniform2752CoupledInstall
import Uniform2752CoupledDisj
import Uniform2752ReaderPhysicalKinds

/-! ReaderPM2752. The actual coefficient installation preserves every
ring tuple. No restriction to examined records or successful runs. -/
namespace Uniform2752.Reader.PM
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.U2754.Images
open Alias29.Images.FieldTree (packHdr0)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Calls.Wire (Ring)
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 550

theorem request_ne_ring (sd : BitVec 128) (a : Address) (r : Ring) :
    request sd a ≠ ringQuery r := by
  have low := hdr_low (if false = true then 1 else 0) a.1.1.val a.1.2.2.val a.2.val
  have eq : (request sd a).2.toNat =
      (packHdr0 1 (if false = true then 1 else 0) a.1.1.val a.1.2.2.val a.2.val 0 0).toNat +
        (BitVec.ofNat 64 a.1.2.1.val).toNat * 2^64 + sd.toNat * 2^128 :=
    wirePrf_toNat false a.1.1.val a.1.2.1.val a.1.2.2.val a.2.val sd
  have hr : (ringQuery r).2.toNat = r.packet := by
    simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound]
  have tag := ring_low r
  intro e
  rw [e, hr] at eq
  omega

variable {D : Finset Query} {J : Type} (slots : J ↪ Ring)
    (inside : ∀ j, ringQuery (slots j) ∈ D)

def ringCells : J ↪ ↥D :=
  ⟨fun j => ⟨ringQuery (slots j), inside j⟩,
    fun _ _ h => slots.injective (Physical.ring_inj (congrArg Subtype.val h))⟩

variable (sd : BitVec 128) (cover : ∀ a, request sd a ∈ D) (r : RawTable)

theorem tuple_read (z : ↥D → BitVec 256) :
    install sd D cover r z ∘ ringCells slots inside = z ∘ ringCells slots inside :=
  funext fun j => untouched sd D cover r z _ (fun a => request_ne_ring sd a (slots j))

theorem off_tuple (z : ↥D → BitVec 256) (v : J → BitVec 256)
    (q : ↥D) (away : ¬ ∃ j, ringCells slots inside j = q) :
    install sd D cover r (replaceAt (ringCells slots inside) z v) q =
      install sd D cover r z q := by
  by_cases h : ∃ a, select sd D cover a = q
  · obtain ⟨a,rfl⟩ := h
    unfold install
    rw [Uniform2754.Calls.Fair.fill_at, Uniform2754.Calls.Fair.fill_at]
  · have miss : ∀ a, request sd a ≠ q.val :=
      fun a eq => h ⟨a, Subtype.ext eq⟩
    rw [untouched _ _ _ _ _ q miss, untouched sd D cover r z q miss]
    exact dif_neg away

/-- The retained predicate can be adaptive. Only stability from inside
the given fibre at its own fixed addresses is needed. -/
theorem installed_flat (P : (↥D → BitVec 256) → Prop)
    (keep : ∀ f g, P f → (∀ q, (¬ ∃ j, ringCells slots inside j = q) → g q = f q) → P g)
    (x y : J → BitVec 256) :
    (∑ z, if P (install sd D cover r z) ∧ install sd D cover r z ∘ ringCells slots inside = x
       then (1 : ℚ) else 0) =
    ∑ z, if P (install sd D cover r z) ∧ install sd D cover r z ∘ ringCells slots inside = y
       then (1 : ℚ) else 0 := by
  simp only [tuple_read]
  exact flat (ringCells slots inside) (fun z => P (install sd D cover r z))
    (fun z hz v => keep _ _ hz (off_tuple slots inside sd cover r z v)) x y

#print axioms request_ne_ring
#print axioms tuple_read
#print axioms off_tuple
#print axioms installed_flat
end
end Uniform2752.Reader.PM
