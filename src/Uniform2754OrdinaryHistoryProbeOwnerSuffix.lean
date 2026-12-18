import Uniform2754OrdinaryHistoryProbeOwnerPlane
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

def labeled (r : Ranks Vector11) (c : N → PhysicalRanks.Column) (j : N → Vector11)
    (p : X → Path) (w : Path) (x : N → X) (y : Fin n → Blend.Draw X Vector11) :=
  terminal r
    (Sum.elim (fun i => completePath (p (x i)) (c i))
      (fun i => completePath (p (y i).1) (y i).2.1))
    (Sum.elim c (fun i => (y i).2.1))
    (Sum.elim j (fun i => (y i).2.2)) w

theorem exactSuffix (r : Ranks Vector11) (c : N → PhysicalRanks.Column) (j : N → Vector11)
    (p : X → Path) (w : Path) (x : N → X) (y : Fin n → Blend.Draw X Vector11) :
    Center.suffix r c j p w x (List.ofFn y) ↔ labeled r c j p w x y := by
  let R := {d : Blend.Draw X Vector11 // d ∈ List.ofFn y}
  let g : Fin n → R := fun k => ⟨y k,List.mem_ofFn.mpr ⟨k,rfl⟩⟩
  let e : N ⊕ Fin n → N ⊕ R := Sum.map id g
  have onto : Function.Surjective e := by
    rintro (i|⟨d,h⟩)
    · exact ⟨.inl i,rfl⟩
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨.inr k,rfl⟩
  have lift {A : Type} (f : N → A) (h : Blend.Draw X Vector11 → A) :
      (Sum.elim f (fun d : R => h d.val)) ∘ e = Sum.elim f (fun k => h (y k)) := by
    funext a
    cases a <;> rfl
  have h := relabel onto r
    (Sum.elim (fun i => completePath (p (x i)) (c i))
      (fun d : R => completePath (p d.val.1) d.val.2.1))
    (Sum.elim c (fun d : R => d.val.2.1))
    (Sum.elim j (fun d : R => d.val.2.2)) w
  rw [lift _ (fun d => completePath (p d.1) d.2.1),
      lift _ (fun d => d.2.1),lift _ (fun d => d.2.2)] at h
  exact h.symm

#print axioms exactSuffix
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
