import Mathlib.Data.Fintype.EquivFin

/-! Reversible changes of observation on a fixed offer. See ReaderSeededQuotas2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LiveFees
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {W A : Type} [Fintype W] (offer : W → Prop) (obs : W → A)

def offerFiber (x : A) : Finset W := univ.filter fun w => offer w ∧ obs w = x

def FiberBalance : Prop := ∀ x y, (offerFiber offer obs x).card = (offerFiber offer obs y).card

theorem balanced_moves_iff (a : A) :
    FiberBalance offer obs ↔
      ∃ move : A → A → W → W, ∀ v, offer v → ∀ y,
        let z := move (obs v) y v
        offer z ∧ obs z = y ∧ move y (obs v) z = v := by
  let F := offerFiber offer obs
  constructor
  · intro balance
    let e : ∀ x, ↥(F x) ≃ ↥(F a) := fun x => Fintype.equivOfCardEq (by
      rw [Fintype.card_coe,Fintype.card_coe]
      exact balance x a)
    let move := fun (x y : A) (v : W) =>
      if h : v ∈ F x then ((e y).symm (e x ⟨v,h⟩)).val else v
    refine ⟨move,?_⟩
    intro v live y z
    have hv : v ∈ F (obs v) := mem_filter.mpr ⟨mem_univ _,live,rfl⟩
    let u := (e y).symm (e (obs v) ⟨v,hv⟩)
    have eq : z = u.val := dif_pos hv
    obtain ⟨ok,read⟩ := (mem_filter.mp u.property).2
    rw [eq]
    refine ⟨ok,read,?_⟩
    have back : move y (obs v) u.val = ((e (obs v)).symm (e y u)).val := dif_pos u.property
    rw [back]
    simp only [u, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  · rintro ⟨move,valid⟩
    have le (x y : A) : (F x).card ≤ (F y).card := by
      have spec (v) (hv : v ∈ F x) : move x y v ∈ F y ∧ move y x (move x y v) = v := by
        obtain ⟨live,read⟩ := (mem_filter.mp hv).2
        obtain ⟨ok,atY,back⟩ := valid v live y
        rw [← read]
        exact ⟨mem_filter.mpr ⟨mem_univ _,ok,atY⟩,back⟩
      refine card_le_card_of_injOn (move x y) (fun v hv => (spec v hv).1) ?_
      intro v hv w hw same
      rw [← (spec v hv).2,← (spec w hw).2,same]
    exact fun x y => le_antisymm (le x y) (le y x)

#print axioms balanced_moves_iff
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LiveFees
