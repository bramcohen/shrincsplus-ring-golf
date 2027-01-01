import Uniform2752LargeFirstBoundaryPlan
import Uniform2752LargeFirstWitness

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace BoundaryFrame
open Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Geometry

def residue (w : Path) (t : ℕ) (y : Site) := ((y.val : ℤ) - (w.site t).val) % 2049

theorem first_offset {w : Path} {j i x : ℕ} {y : Site}
    (hi : i ≤ 8) (hx : x ≤ 2^i)
    (mark : (frame w j).atSite i y (1024+x)) :
    let r := residue w (j+1+i) y
    (513 ≤ r ∧ r ≤ 1024 ∨ 1025 ≤ r ∧ r ≤ 1536) ∧
    (0 < x → x < 2^i → (514 ≤ r ∧ r ≤ 1023 ∨ 1026 ≤ r ∧ r ≤ 1535)) := by
  have maxp : 2^i ≤ 256 := Nat.pow_le_pow_right (by decide) hi
  have word := position w (j+1) i
  have bound := small i (read w (j+1) i)
  generalize encode i (read w (j+1) i) = u at word bound
  rw [w.follows] at word
  have a := step_mul (w.site j) (!(w.dir j)) (2^i)
  have b := step_mul (w.site j) (w.dir j) (2^i)
  have e : size i * ((Sibling w j).val : ℤ) = (((Sibling w j).val * 2^i : ℕ) : ℤ) := by
    unfold size
    push_cast
    ring
  have pow : size i = ((2^i : ℕ) : ℤ) := by simp [size]
  unfold frame FrameOf.atSite at mark
  simp only [Geometry.same,orient] at mark
  rw [e] at mark
  simp only [pow] at mark
  unfold Sibling at mark
  dsimp only [residue]
  cases h : w.dir j <;>
    simp only [h,Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false,
      Bool.false_eq_true,if_true,if_false,zero_mul,one_mul] at mark word a b
  · have r : ((y.val : ℤ) - (w.site (j+1+i)).val) % 2049 =
        1024+2*((2^i : ℕ) : ℤ)-x-u := by omega
    rw [r]
    exact ⟨Or.inr (by omega),fun _ _ => Or.inr (by omega)⟩
  · have r : ((y.val : ℤ) - (w.site (j+1+i)).val) % 2049 =
        1024-((2^i : ℕ) : ℤ)+x-u := by omega
    rw [r]
    exact ⟨Or.inl (by omega),fun _ _ => Or.inl (by omega)⟩

end BoundaryFrame
namespace BoundaryFrame
open Contacts Contacts.Sieve.Large Contacts.Sieve.Small

theorem marker_separation {xs : List Arc} {ys : List Marker} {j q : ℕ}
    {w : Path} {p : Tapes (Fin q)} {l : Fin q}
    (early : j < 36) (pos : ∀ a ∈ ys, inside a) (r : Pick xs ys)
    (mark : (frame w j).marker p (j+1) (age xs ys r) (coordX xs ys r) l) :
    let t := j+1+age xs ys r
    p.pos l t ≠ w.site t ∧ (t = 44 → residue w t (p.pos l t) ∉ Witness.offsets) := by
  intro t
  have hi : age xs ys r ≤ 8 := by cases r <;> simp only [age] <;> omega
  obtain ⟨lo,up,atY⟩ := mark
  unfold Geometry.size at up
  have hx : (coordX xs ys r).toNat ≤ 2^(age xs ys r) := by
    exact_mod_cast (show ((coordX xs ys r).toNat : ℤ) ≤ 2^(age xs ys r) by omega)
  rw [← Int.toNat_of_nonneg lo] at atY
  obtain ⟨away,interior⟩ := first_offset hi hx atY
  constructor
  · intro same
    have zero : residue w t (p.pos l t) = 0 := by simp [residue,same]
    unfold t at zero
    omega
  intro date
  have strict : 0 < (coordX xs ys r).toNat ∧ (coordX xs ys r).toNat < 2^(age xs ys r) := by
    unfold t at date
    cases r with
    | inl a => simp only [age] at date; omega
    | inr a =>
      simp only [age,coordX,Int.toNat_natCast]
      exact pos _ (List.get_mem ys a)
  have gaps := interior strict.1 strict.2
  unfold t
  simp only [Witness.offsets,mem_insert,mem_singleton]
  omega

end BoundaryFrame
namespace BoundaryFrame
open Contacts Contacts.Sieve.Large Contacts.Sieve.Small

theorem marker_not_guard {xs : List Arc} {ys : List Marker} {j q n : ℕ}
    {w : Path} {p : Tapes (Fin q)} {l : Fin q}
    (early : j < 36) (pos : ∀ a ∈ ys, inside a) (r : Pick xs ys)
    (mark : (frame w j).marker p (j+1) (age xs ys r) (coordX xs ys r) l)
    {g : Fin n → Fin q} (off : ∀ i, residue w 44 (p.pos (g i) 44) ∈ Witness.offsets)
    (date : j+1+age xs ys r = 44) (i : Fin n) : l ≠ g i := by
  have h := (marker_separation early pos r mark).2 date
  rw [date] at h
  intro eq
  rw [eq] at h
  exact h (off i)

end BoundaryFrame
#print axioms BoundaryFrame.first_offset
#print axioms BoundaryFrame.marker_separation
#print axioms BoundaryFrame.marker_not_guard
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
