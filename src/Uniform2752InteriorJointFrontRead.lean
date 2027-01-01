import Uniform2752InteriorBandFinishRate
import Uniform2752InteriorBandFirstTerms
import Uniform2752InteriorBandExclusion
import Uniform2752InteriorBandEdges

/-! JointFrontRead2752. -/
namespace Uniform2752InteriorBandRates
open Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
open Short2755.Primary.RootGame.Alias29.Contacts.BandSites
open Uniform2752InteriorBandFirstTerms
set_option autoImplicit false

def readFront (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs)
    (f : Fin 8) : Front :=
  let p := (rates K P I).front.getD f.val (0,0)
  ⟨p.1,p.2⟩

theorem Cert.firstAge {K : Consts} {P : Uniform2752InteriorBandPrice.Consts}
    {I : Inputs} {v : List (List ℕ)} (h : Cert K P I v) (u : 0 < K.u)
    (f : Fin 8) (t : Slot) (eq : t.val = I.j) (i : Fin 9)
    (short : I.triple = true → i.val ≤ 1) :
    let F := readFront K P I f
    let s := (Role.first t i).date
    (site K I v s (I.j/4) f.val false : ℚ) / K.u ≤
      if s ≤ 4*(I.j/4)+10 then (F.early : ℚ) else F.late := by
  intro F s
  have date : s = I.j+1+i.val := by simp [s,Role.date,eq]
  have hi : s < stop I := by
    unfold stop
    split
    · rename_i ht
      have := short ht
      omega
    omega
  have bound := h.front u f.val f.isLt s (by omega) hi
  dsimp only at bound
  have iffCut : s < cut I ↔ s ≤ 4*(I.j/4)+10 := by unfold cut; omega
  by_cases b : s ≤ 4*(I.j/4)+10
  · rw [if_pos b]
    rw [if_pos (iffCut.mpr b)] at bound
    exact bound
  rw [if_neg b]
  rw [if_neg (mt iffCut.mp b)] at bound
  exact bound

theorem firstRate (F : Front) (c e : ℕ) :
    firstPrice F.early F.late c e = (F.rate c e : ℚ) := by
  have clip (x y : ℕ) : ((x-y : ℕ) : ℚ) = max 0 ((x : ℚ)-y) := by
    rcases le_total y x with h | h
    · rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr h))]
  unfold firstPrice Front.rate
  rw [Nat.cast_max,clip F.early c,clip F.late (c-e)]
  conv_rhs => rw [max_assoc,max_left_comm (_ - _) 0 _,← max_assoc,max_self]

#print axioms Cert.firstAge
#print axioms firstRate
end Uniform2752InteriorBandRates
