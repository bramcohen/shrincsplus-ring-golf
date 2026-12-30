import Uniform2752InteriorBandFlagSite
import Uniform2752InteriorBandTenSite
import Uniform2752InteriorBandFlagClass
import Uniform2752InteriorBandGrouped
import Uniform2752InteriorBandReuse

/-! Descriptor substitution for a complete slot. See InteriorSlotCost2752.md. -/
namespace Uniform2752InteriorBandRates
open Uniform2752InteriorBandTransport Uniform2752InteriorBandTransportCheck
set_option autoImplicit false

abbrev Descriptor := Nat → Uniform2752InteriorBandPrice.Grouped

def descOf (I : Inputs) : Descriptor :=
  fun c => Uniform2752InteriorBandPrice.group (I.tariffOf c)

theorem descOf_eq (I : Inputs) (D : Descriptor)
    (h : ∀ c, Uniform2752InteriorBandPrice.group (I.tariffOf c) = D c) :
    D = descOf I := funext fun c => (h c).symm

def perFT (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs) (D : Descriptor) (T : Tables) (sel : List (List Nat)) (t : Nat) :
    List (List Nat × (Nat × Nat)) :=
  let block := t / 4
  if t = I.j then List.replicate 8 (zero10, (K.cost, K.unit))
  else
    (rowFlags block).map fun flags =>
      let stop := if t < I.j then t + 2 else min 46 (t + 10)
      let v := (List.range (stop - t)).map fun i => flagSite K I T sel (t + i) block flags
      if t < I.j then
        let count := (v.filter (· ≠ 0)).length
        let a := (if count = 2 then [K.alpha / 2, K.alpha / 2] else [0, if count = 0 then 0 else K.alpha]) ++
          List.replicate 8 0
        (a, (cdiv (vmax v * count * K.cost) K.unit, vmax v))
      else if t ≤ 35 then
        tenSite K P (D (I.cover.getD t 0)) (fun i => flagSite K I T sel (t+i) block flags)
      else
        (zero10, (complete K.cost K.unit (44 - t) (vmax (v.drop 2)) + cdiv ((v.take 2).foldl (· + ·) 0 * K.cost) K.unit,
          vmax v))

theorem perFT_eq (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs)
    (D : Descriptor) (T : Tables) (sel : List (List Nat)) (t : Nat) (hD : D = descOf I) :
    perFT K P I D T sel t = perT K P I T sel t := by
  rw [hD]
  simp only [perFT,perT,rowFlags_eq,List.map_map,Function.comp_def,descOf]
  split
  · rfl
  apply List.map_congr_left
  intro f _
  have e (n : Nat) (hn : n ≤ 10) :
      (List.range n).map (fun i => flagSite K I T sel (t+i) (t/4) (flagClass (t/4) f)) =
      (List.range n).map (fun i => siteT K I T sel (t+i) (t/4) f false) := by
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    rw [flagSite_eq]
    exact classSite_eq _ _ _ _ _ _ _ (by omega)
  split
  · rw [e _ (by omega)]
  · split
    · have n : min 46 (t+10) - t = 10 := by omega
      simp only [tenSite_eq,Uniform2752InteriorBandPrice.price_grouped,n,e 10 (by omega)]
    · rw [e _ (by omega)]

def perF (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs)
    (D : Descriptor) (sel : List (List Nat)) (t : Nat) :=
  perFT K P I D (bandTables I sel) sel t

theorem perF_eq (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs)
    (D : Descriptor) (sel : List (List Nat)) (t : Nat)
    (hn : I.tables false = FN) (hD : D = descOf I) :
    perF K P I D sel t = per K P I (sel.take t) t := by
  rw [perF,perFT_eq K P I D _ sel t hD,perT_eq K P I sel t hn]

#print axioms descOf_eq
#print axioms perFT_eq
#print axioms perF_eq
end Uniform2752InteriorBandRates
