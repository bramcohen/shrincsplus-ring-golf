import Uniform2754OrdinaryHistoryProbePickBundle
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


variable {H : Type} [Fintype H] [DecidableEq H]
    (e : N ⊕ Fin n ≃ H) (T : H → Finset X)

def onCenter (e : N ⊕ Fin n ≃ H) (y : H → Rest X) : N → Rim.Draw Vector11 :=
  fun j => ((y (e (.inl j))).1.2,(y (e (.inl j))).2)
def centerPaths (e : N ⊕ Fin n ≃ H) (y : H → Rest X) : N → X :=
  fun j => (y (e (.inl j))).1.1
def onOther (e : N ⊕ Fin n ≃ H) (y : H → Rest X) : Fin n → Rest X :=
  fun j => y (e (.inr j))
def divided (e : N ⊕ Fin n ≃ H) (y : H → Rest X) :=
  (onCenter e y,centerPaths e y,onOther e y)

theorem byLabels (f : (N → Rim.Draw Vector11) → (N → X) → (Fin n → Rest X) → ℚ) :
    (∑ y ∈ outfits T,f (onCenter e y) (centerPaths e y) (onOther e y)) =
      ∑ d : N → Rim.Draw Vector11,∑ x ∈ Fintype.piFinset (fun j => T (e (.inl j))),
      ∑ u ∈ outfits (fun j => T (e (.inr j))),f d x u := by
  let A := Fintype.piFinset (fun j => T (e (.inl j)))
  let B := outfits (fun j => T (e (.inr j)))
  trans ∑ t ∈ (univ : Finset (N → Rim.Draw Vector11)) ×ˢ A ×ˢ B,f t.1 t.2.1 t.2.2
  · refine sum_bij (fun y _ => divided e y) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      have h := Fintype.mem_piFinset.mp hy
      exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨Fintype.mem_piFinset.mpr
        (fun i => (mem_product.mp (mem_product.mp (h (e (.inl i)))).1).1),
        Fintype.mem_piFinset.mpr (fun i => h (e (.inr i)))⟩⟩
    · intro y _ z _ h
      funext j
      obtain ⟨i,rfl⟩ := e.surjective j
      cases i with
      | inl i =>
        have a := congrFun (congrArg Prod.fst h) i
        have b := congrFun (congrArg (fun t => t.2.1) h) i
        exact Prod.ext (Prod.ext b (congrArg (fun t : Rim.Draw Vector11 => t.1) a)) (congrArg (fun t : Rim.Draw Vector11 => t.2) a)
      | inr i => exact congrFun (congrArg (fun t => t.2.2) h) i
    rintro ⟨d,x,u⟩ h
    obtain ⟨hx,hu⟩ := mem_product.mp (mem_product.mp h).2
    let y := Sum.elim (fun j => ((x j,(d j).1),(d j).2)) u
    refine ⟨y ∘ e.symm,?_,?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [Function.comp_apply,e.symm_apply_apply]
      cases i with
      | inl i =>
        simp only [y,Sum.elim_inl,mem_product,mem_univ,and_true]
        exact Fintype.mem_piFinset.mp hx i
      | inr i => exact Fintype.mem_piFinset.mp hu i
    apply Prod.ext
    · funext i
      simp [divided,onCenter,y]
    apply Prod.ext
    · funext i
      simp [divided,centerPaths,y]
    funext i
    simp [divided,onOther,y]
  rw [sum_product]
  apply sum_congr rfl
  intro d _
  rw [sum_product]

#print axioms byLabels
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
