import Uniform2752ReaderLinked
import Uniform2752ReaderFour

/-! Audit 12 §3.1. Include missing linked packets in the upper
family as free nonchain cells. Existing recorded and upper cells keep
their prescriptions and all their answer data. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open _root_.Alias29.Images.Pk (merge repeatQ)
open _root_.Alias29.U2752.Verifier.Leaf (Packet)
open Uniform2754.Calls.Wire (Ring)
open Outer.Joint.ExtMeterB.Seed
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 10000

namespace PacketLinks
variable (site : Packet → Prop)

inductive Linked : Query → Prop
  | root (p : BitVec 128 × BitVec 128) : Linked (merge p)
  | middle (a : BitVec 256) : Linked (repeatQ 0 a)
  | last (b : BitVec 256) : Linked (repeatQ 1 b)
  | first (p : Packet) (ok : Allowed site p) : Linked p.query
  | again (p : Packet) (ok : Allowed site p) (a : BitVec 256) : Linked (p.repeatQuery a)

theorem linked_low {q : Query} (h : Linked site q) : Low q := by
  cases h with
  | root p => exact low_merge p
  | middle a => exact (low_repeat a).1
  | last a => exact (low_repeat a).2
  | first p _ =>
    rw [p.query_eq]
    apply low_packet
    rw [p.input_head, BitVec.toNat_ofNat, Packet.head, Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 2^64)]
    omega
  | again p _ a =>
    rw [p.repeatQuery_eq]
    apply low_packet
    rw [p.again_head, BitVec.toNat_ofNat, Packet.head, Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 2^64)]
    omega

theorem not_ring {q : Query} (h : Low q) (r : Ring) : q ≠ ringQuery r := by
  rintro rfl
  have e : (ringQuery r).2.toNat = r.packet := by
    show (BitVec.ofNat _ r.packet).toNat = r.packet
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Ring.bound r)
      (by rw [show (ringQuery r).fst = 0 from rfl]))
  have hz := h.2.1
  rw [e, ring_low] at hz
  contradiction

variable {sz : Sizes} (U : UData sz) (R : RData)

def extended : UData sz :=
  { U with
    cells := U.cells ∪ pool (fun q => Linked site q ∧ q ∉ R.cells)
    chain := fun q => q ∈ U.cells ∧ U.chain q
    fixedP := fun q => q ∈ U.cells ∧ U.fixedP q }

theorem covered {q : Query} (h : Linked site q) :
    q ∈ R.cells ∨ q ∈ (extended site U R).cells := by
  by_cases hr : q ∈ R.cells
  · exact Or.inl hr
  · exact Or.inr (Finset.mem_union.mpr (Or.inr (in_pool (linked_low site h) ⟨h,hr⟩)))

theorem live (h : PhysLive U) : PhysLive (extended site U R) :=
  fun q hq => h q hq.2

theorem shape (h : UpShape U) : UpShape (extended site U R) := by
  intro q hq
  rcases Finset.mem_union.mp hq with old | new
  · exact h q old
  · have l := (linked_low site (of_pool new).1).2.1
    exact Or.inr (Or.inl (by omega))

theorem presc (q : Query) :
    (extended site U R).Presc q ↔ q ∈ U.cells ∧ U.Presc q := by
  by_cases h : q ∈ U.cells <;> simp [UData.Presc, extended, h]

theorem same (q : Query) (h : q ∈ U.cells) (es : History sz) :
    (extended site U R).ans es q = U.ans es q ∧
    ((extended site U R).Hit es q ↔ U.Hit es q) := by
  by_cases hc : U.chain q
  · simp [UData.ans, UData.Hit, extended, h, hc]; rfl
  · by_cases hf : U.fixedP q <;> simp [UData.ans, UData.Hit, extended, h, hc, hf]

theorem added (q : Query) (h : q ∉ U.cells) (es : History sz) :
    (extended site U R).ans es q = none ∧ ¬ (extended site U R).Hit es q := by
  simp [UData.ans, UData.Hit, extended, h]

end PacketLinks
end
end Uniform2754.Compiler.Tape.ReaderService
