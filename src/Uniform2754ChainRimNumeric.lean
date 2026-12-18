import Uniform2754ChainRimPack
import Uniform2754ChainRimAxis
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

abbrev LineTriple := _root_.Uniform2754.ChainRimPack.Row

structure Profile (u : ℕ) (b : Fin 11) (n : ℚ) (D : ℕ) (x : Masks.Mask) where
  data : Fin (radix b.val) → LineTriple
  cap : ∀ i,(data i).size ≤ 620000
  centered : ∀ i,(data i).left.poly.map (Nat.castRingHom ℚ) =
    C (D : ℚ) * factor .centered u False False n b i x
  general : ∀ i,(data i).mid.poly.map (Nat.castRingHom ℚ) =
    C ((D : ℚ)*4096) * factor .pending u True False n b i x
  late : ∀ i,(data i).right.poly.map (Nat.castRingHom ℚ) =
    C ((D : ℚ)*4096) * factor .pending u True True n b i x

variable {u D : ℕ} {b : Fin 11} {n : ℚ} {x : Masks.Mask}

def denom (D k l t : ℕ) := (D:ℚ)^k * ((D:ℚ)*4096)^(l+t)

theorem Profile.normalize (p : Profile u b n D x) (i : Fin (radix b.val)) (k l t j : ℕ) :
    ((((p.data i).left.poly^k * (p.data i).mid.poly^l *
      (p.data i).right.poly^t).coeff j : ℕ) : ℚ) =
      denom D k l t * (three u b n i x k l t).coeff j := by
  let P := (p.data i).left.poly^k * (p.data i).mid.poly^l * (p.data i).right.poly^t
  have eq : P.map (Nat.castRingHom ℚ) = C (denom D k l t) * three u b n i x k l t := by
    simp only [P,Polynomial.map_mul,Polynomial.map_pow,p.centered,p.general,p.late,
      three,denom,map_mul,map_pow,pow_add]
    ring
  have a := congrArg (fun a : ℚ[X] => a.coeff j) eq
  simp only [P,coeff_map,coeff_C_mul] at a
  exact a

def Profile.packed (p : Profile u b n D x) (q : ℕ) :=
  ∑ i,(p.data i).number q

def multiplier (D q l t : ℕ) := denom D (q-l-t) l t *
  (q.choose t : ℚ) * ((q-t).choose l : ℚ)

theorem Profile.group {A : Type} [Fintype A] [DecidableEq A]
    (p : Profile u b n D x) (q : ℕ)
    (idx : Fin (radix b.val) → A) (catalogue : A → LineTriple)
    (same : ∀ i, p.data i = catalogue (idx i)) (freq : A → ℕ)
    (ok : ∀ j,freq j = (univ.filter (fun i => idx i = j)).card) :
    p.packed q = ∑ j : A,freq j * (catalogue j).number q := by
  unfold packed
  rw [←sum_fiberwise_of_maps_to (show ∀ i ∈ (univ : Finset (Fin (radix b.val))),
    idx i ∈ (univ : Finset A) from fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [ok]
  suffices z : ∀ j ∈ (univ.filter (fun a => idx a=i)),(p.data j).number q = (catalogue i).number q by
    rw [sum_congr rfl z,sum_const,nsmul_eq_mul,Nat.cast_id]
  intro j hj
  rw [same,(mem_filter.mp hj).2]

theorem Profile.extract (p : Profile u b n D x) (q j k l t : ℕ)
    (ht : radix b.val ≤ 2025) (hq : q≤28) (h : k+l+t=q) (hj : j≤q) :
    (_root_.Uniform2754.Small.Packed.limb _root_.Uniform2754.ChainRimPack.scale (p.packed q) (j+cell q l t) : ℚ) =
      multiplier D q l t * ∑ i,(three u b n i x k l t).coeff j := by
  have pop : (∑ _ : Fin (radix b.val), (1:ℕ)) ≤ 2025 := by simpa using ht
  have z := batch p.data (fun _ => 1) p.cap pop hq h hj
  simp only [one_mul] at z
  rw [Profile.packed,z]
  simp only [Nat.cast_mul,Nat.cast_sum,p.normalize,←mul_sum,multiplier,show q-l-t=k by omega]
  ring

#print axioms Profile.extract
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack




theorem aggregateAxis {u D : ℕ} {b : Fin 11} {n : ℚ}
    (p : ∀ x,Profile u b n D x) (m : Mask) (q j k l t : ℕ)
    (ht : radix b.val ≤ 2025) (hq : q≤28) (h : k+l+t=q) (hj : j≤q) :
    (∑ x : Masks.Mask, orientation m x *
      (_root_.Uniform2754.Small.Packed.limb _root_.Uniform2754.ChainRimPack.scale ((p x).packed q) (j+cell q l t) : ℚ)) =
      multiplier D q l t * ((radix b.val:ℚ) * axis u b m n k l t j) := by
  have pos : 0 < (radix b.val:ℚ) := by exact_mod_cast (Paths.limits b.val).1
  have key (s : ℚ) : (radix b.val:ℚ)*(s/(radix b.val:ℚ))=s := by
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ pos.ne']
  simp only [Profile.extract _ q j k l t ht hq h hj,axis,avg,Fintype.card_fin,
    key,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring

#print axioms aggregateAxis
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
