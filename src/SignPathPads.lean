import SignPathTriples

/-! Specialize the path routines' frames to the third word of each
triple, including all the addresses inside their own output strips. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open HT3 (dst value)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {s t : MachineState} {p : Place} {k : Fin 4} {r : Nat} {ps : Lower.Pairs}

theorem pad_outside (i : Fin 36) (n : Nat) (hn : n < 36) :
    pad i ≠ dst (n+1) ∧ pad i ≠ dst (n+1)+8 := by
  have size := OwnerPath.dst_nat (k := n+1) (by omega)
  have padSize := pad_nat i
  constructor
  · intro h
    rw [h] at padSize
    omega
  · intro h
    rw [h,BitVec.toNat_add,size,show (8 : Word).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega : 0x710e0 - 24*(n+1) + 8 < 2^64)] at padSize
    omega

def SamePads (s t : MachineState) := ∀ i, t.getMem (pad i) = s.getMem (pad i)

theorem SamePads.trans {u : MachineState} (f : SamePads s t) (g : SamePads t u) :
    SamePads s u := fun i => (g i).trans (f i)

theorem same_of_range (keep : ∀ x : Word, 0x70d80 ≤ x.toNat → x.toNat < 0x710e0 →
    t.getMem x = s.getMem x) : SamePads s t := by
  intro i
  exact keep _ (by rw [pad_nat]; omega) (by rw [pad_nat]; omega)

theorem attached {entry : MachineState} {h : Hash} {n b : Nat} {a : BitVec 256}
    (hit : AttachedEntry entry h s t n b a p) : SamePads s t := by
  apply same_of_range
  intro x lo _
  refine (hit.memory x ?_).trans ((reply_frame s a).mem x ?_)
  · refine ⟨by unfold Alias29.Images.Fields.Outside; omega,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd lo (by decide)
  · refine ⟨?_,?_,.inr (by omega)⟩ <;> rintro rfl <;> exact absurd lo (by decide)

theorem same_of_frame (frame : HT3.PathFrame s t) : SamePads s t :=
  fun i => frame (pad i) (by rw [pad_nat]; omega) (pad_outside i)

/-- The selected height ends the strip at field 144. The existing
owner output frame thus already protects the padding words. -/
theorem owner_frame (out : OwnerPath.Output (owner k) r (ownerStart k) ps s t) :
    HT3.PathFrame s t := by
  intro x high away
  apply out.frame x (by rintro rfl; exact absurd high (by decide))
  intro q hq
  have endEq := total k
  exact away (ownerStart k + q) (by omega)

theorem SamePads.zero (h : SamePads s t) (z : ZeroPads s) : ZeroPads t :=
  fun i => (h i).trans (z i)

namespace Walk

/-- Only the caller gaps need separate padding facts. The path
routine fields are returned by the two strengthened run theorems. -/
structure Frames (w : Walk p t) : Prop where
  top : HT3.PathFrame w.topIn w.topOut
  lower : ∀ l, HT3.PathFrame (w.lowerIn l) (w.lowerOut l)
  after3 : SamePads w.topOut (w.lowerIn .ht2)
  after2 : SamePads (w.lowerOut .ht2) (w.lowerIn .ht1)
  after1 : SamePads (w.lowerOut .ht1) (w.lowerIn .ht0)
  after0 : SamePads (w.lowerOut .ht0) w.ownerIn

theorem retained_pads (w : Walk p t) (frames : w.Frames) : SamePads w.topIn t := by
  intro i
  rw [same_of_frame (owner_frame w.ownerRun) i,frames.after0 i,
    same_of_frame (frames.lower .ht0) i,frames.after1 i,
    same_of_frame (frames.lower .ht1) i,frames.after2 i,
    same_of_frame (frames.lower .ht2) i,frames.after3 i,same_of_frame frames.top i]

theorem triples_from_initial (w : Walk p t) (bound : w.Bounded) (frames : w.Frames)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (before : SamePads (initialState legacy2752 .sign input) w.topIn) :
    ∃ path : (i : Fin 36) → Fin (2^104 * Verifier.pathRadix (Wire.pathMod (profile p) i)),
      ∀ i, (t.getMem (addr i + 16) ++ (t.getMem (addr i + 8) ++ t.getMem (addr i))).toNat =
          (path i).val ∧
        ∃ x, ∃ h : w.Source i x,
          path i = Wire.pathField (profile p) i (value x.1 x.2) (bound i x h) :=
  w.triples bound ((w.retained_pads frames).zero (before.zero (initial_zero input)))

#print axioms retained_pads
#print axioms triples_from_initial
end Walk
end Alias29.U2752.Signer.Scan.PathWire
