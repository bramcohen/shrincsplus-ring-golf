import Uniform2752InteriorJointSlotDiscount
import Uniform2752InteriorBandLayout
import Uniform2752InteriorBandWindowRate

/-! JointRootWindow2752. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
open Finset Uniform2752InteriorBandRates RootElim
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
variable {ι : Type} [Fintype ι] {L : Layout ι} {t : Slot} {m : Finset ι}
    {K : Consts} {P : Uniform2752InteriorBandPrice.Consts} {I : Inputs}
    {v : List (List ℕ)}

theorem slotRange (first : L.first.val = I.j) (off : t ≠ L.first)
    (hm : m ∈ L.model.Mon t) {y : ι} (hy : y ∈ m) :
    let s := (L.atSite y).role.date
    t.val ≤ s ∧ s-t.val < (if t.val < I.j then t.val+2 else min 46 (t.val+10))-t.val := by
  have own : (L.atSite y).role.root = some t := L.owner hm hy
  obtain ⟨low,high⟩ := Role.window own
  refine ⟨low,?_⟩
  have lim := (L.atSite y).limit
  split
  · rename_i early
    have h := L.member.mp hm
    rw [valid,if_neg off] at h
    rcases h with ⟨x,rfl,one⟩|⟨late,_⟩
    · obtain rfl := mem_singleton.mp hy
      rcases one with e|e <;> rw [e,Role.date] <;> omega
    · have lt : L.first.val < t.val := late
      omega
  · omega

def readSlot (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs)
    (t : Slot) (f : Fin 8) : Uniform2752InteriorBandMatrix.Slot :=
  let p := ((rates K P I).slots.getD t.val []).getD f.val (0,0)
  ⟨p.1,p.2⟩

theorem slotCap (h : Cert K P I v) (first : L.first.val = I.j) (off : t ≠ L.first)
    (f : Fin 8) (hm : m ∈ L.model.Mon t) {y : ι} (hy : y ∈ m) :
    site K I (v.take t.val) (L.atSite y).role.date (t.val/4) f.val false ≤
      (readSlot K P I t f).maximum := by
  obtain ⟨lo,hi⟩ := slotRange first off hm hy
  have bound := site_le K I (v.take t.val) t.val f.val _ hi
  rw [Nat.add_sub_of_le lo] at bound
  have ne : t.val ≠ I.j := fun eq => off (Fin.ext (eq.trans first.symm))
  unfold readSlot
  rw [h.charge t.isLt f.isLt,entry,if_neg ne]
  dsimp only
  split_ifs <;> exact bound

theorem rootDiscount (h : Cert K P I v) (first : L.first.val = I.j) (off : t ≠ L.first)
    (f : Fin 8) (hu : 0 < K.u) (hc : 0 < K.cost) (n : ℕ)
    (H H' : Slot → ℚ) (p q : ι → ℚ) (d : ι → ℕ)
    (base : H t ≤ ((readSlot K P I t f).fee : ℚ)/K.cost)
    (net : ((readSlot K P I t f).excluding K.u n : ℚ)/K.cost ≤ H' t)
    (empty : ∅ ∈ L.model.Mon t → L.model.κ t ∅ = 0)
    (cost : ∀ y, L.model.root y = some t →
      p y ≤ (site K I (v.take t.val) (L.atSite y).role.date (t.val/4) f.val false : ℚ)/K.u)
    (cut : ∀ y, L.model.root y = some t → n ≤ d y ∧ q y ≤ max (p y - d y) 0) :
    L.model.Discount H H' p q t := by
  refine Model.discountSlot t _ _ _ n hu hc base ?_ ?_ net
  · intro a ha y hy
    exact (cost y (L.owner ha hy)).trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (slotCap h first off f ha hy)) (by positivity))
  intro a ha nz
  have ne : a ≠ ∅ := by
    rintro rfl
    exact nz (empty ha)
  obtain ⟨y,hy⟩ := Finset.nonempty_iff_ne_empty.mpr ne
  obtain ⟨le,b⟩ := cut y (L.owner ha hy)
  exact ⟨y,hy,b.trans (max_le_max (sub_le_sub_left (Nat.cast_le.mpr le) _) le_rfl)⟩

#print axioms slotRange
#print axioms slotCap
#print axioms rootDiscount
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
