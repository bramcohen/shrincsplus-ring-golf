import Uniform2754OrdinaryHistoryProbeOwners
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Middle
variable {X Y H : Type} [Fintype X] [Fintype Y] [Fintype H] [DecidableEq H] {n : ℕ}
def Symmetric (f : (Fin n → X) → ℚ) :=
  ∀ x (e : Equiv.Perm (Fin n)),f (x ∘ e) = f x
def counts (z : Fin n → H) (h : H) := Fintype.card {i // z i = h}

omit [Fintype H] in
theorem sameCount (U : X → H → ℚ) {f : (Fin n → X) → ℚ} (h : Symmetric f)
    {a b : Fin n → H} (e : counts a = counts b) :
    segment U f a = segment U f b := by
  let w : ∀ c,{i // a i = c} ≃ {i // b i = c} :=
    fun c => Fintype.equivOfCardEq (congrFun e c)
  let v := Equiv.ofFiberEquiv w
  have r (i) : b (v i) = a i := Equiv.ofFiberEquiv_map w i
  rw [segment,segment]
  let y := Equiv.arrowCongr v (Equiv.refl X)
  apply Fintype.sum_equiv y
  intro z
  have q : y z = z ∘ v.symm := rfl
  rw [q,h]
  apply congrArg (fun p => f z * p)
  apply Fintype.prod_equiv v
  intro i
  simp [r]

variable (U : X → H → ℚ) (V : Y → H → ℚ) (f : (Fin n → X) → ℚ) (g : (Fin n → Y) → ℚ)
def grouped :=
  let key := counts (n:=n) (H:=H)
  ∑ m ∈ univ.image key,
    if e : ∃ z,key z = m then
      ((univ.filter fun z => key z = m).card:ℚ) *
        (segment U f e.choose * segment V g e.choose) else 0

theorem byCount (p : Symmetric f) (q : Symmetric g) :
    (∑ a : Fin n → H,segment U f a * segment V g a) = grouped U V f g := by
  let key := counts (n:=n) (H:=H)
  rw [←sum_fiberwise_of_maps_to (show ∀ a ∈ univ,key a ∈ univ.image key from
    fun a ha => mem_image_of_mem key ha)]
  apply sum_congr rfl
  intro m hm
  have h : ∃ z,key z=m := by
    obtain ⟨z,_,e⟩ := mem_image.mp hm
    exact ⟨z,e⟩
  rw [dif_pos h,←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro z hz
  have e : counts z=counts h.choose := (mem_filter.mp hz).2.trans h.choose_spec.symm
  rw [sameCount U p e,sameCount V q e]

#print axioms byCount
end Middle
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
