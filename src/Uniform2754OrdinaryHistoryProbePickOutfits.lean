import Uniform2754OrdinaryHistoryProbePickDirections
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
section
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


variable {H : Type} [Fintype H] [DecidableEq H]
def uniformRank (_ : Vector11) : ℚ := 1 / Fintype.card Vector11

def outfits (T : H → Finset X) :=
  Fintype.piFinset fun j => (T j ×ˢ (univ : Finset PhysicalRanks.Column)) ×ˢ
    (univ : Finset Vector11)

def bundleAt (a : H → X) (u : H → Vector11) (c : H → PhysicalRanks.Column) :
    H → Rest X := fun j => ((a j,c j),u j)

theorem uniformAtoms (T : H → Finset X)
    (f : (H → X) → (H → Vector11) → (H → PhysicalRanks.Column) → ℚ) :
    (∑ a ∈ Fintype.piFinset T, Reentry.avg (fun u => Reentry.avg (f a u))) =
      ∑ y ∈ outfits T,(∏ j,uniformRank (y j).2 / 1020) *
        f (fun j => (y j).1.1) (fun j => (y j).2) (fun j => (y j).1.2) := by
  let g := fun y : H → Rest X => (∏ j,uniformRank (y j).2 / 1020) *
    f (fun j => (y j).1.1) (fun j => (y j).2) (fun j => (y j).1.2)
  let D := (H → X) × (H → Vector11) × (H → PhysicalRanks.Column)
  let z : Finset D := Fintype.piFinset T ×ˢ univ ×ˢ univ
  trans ∑ x ∈ z,g (bundleAt x.1 x.2.1 x.2.2)
  · unfold Reentry.avg
    dsimp only [z]
    rw [sum_product]
    apply sum_congr rfl
    intro a _
    rw [sum_product,sum_div]
    apply sum_congr rfl
    intro u _
    rw [sum_div,sum_div]
    apply sum_congr rfl
    intro c _
    simp only [g,bundleAt,uniformRank,prod_const,card_univ,Fintype.card_fun,
      PhysicalRanks.cardColumn,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
    ring
  refine sum_bij (fun x _ => bundleAt x.1 x.2.1 x.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    simp only [outfits,Fintype.mem_piFinset,bundleAt,mem_product,mem_univ,and_true]
    exact Fintype.mem_piFinset.mp (mem_product.mp hx).1
  · rintro ⟨a,u,c⟩ _ ⟨e,v,b⟩ _ h
    exact Prod.ext (funext fun j => congrArg (fun t : Rest X => t.1.1) (congrFun h j))
      (Prod.ext (funext fun j => congrArg Prod.snd (congrFun h j))
      (funext fun j => congrArg (fun t : Rest X => t.1.2) (congrFun h j)))
  intro y hy
  refine ⟨(fun j => (y j).1.1,fun j => (y j).2,fun j => (y j).1.2),?_,rfl⟩
  exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
    (mem_product.mp (mem_product.mp (Fintype.mem_piFinset.mp hy j)).1).1,
      mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
end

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
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
