import Uniform2754IncompleteWaveLegPoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
namespace Itinerary
variable (i : Itinerary n) {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n}

def point (B : ℕ) (w : Shape n) (j : Fin n) :=
  (if B = 28 then i.first.point 28 j else 1) * i.last.point 32 j *
    (if j ∈ i.endSet then roleMass (w.2 j) else 1)

theorem pointNN (B : ℕ) (w : Shape n) (j : Fin n) : 0 ≤ i.point B w j := by
  have hf := i.first.pointNN 28 j
  have hl := i.last.pointNN 32 j
  unfold point roleMass
  split_ifs <;> positivity

theorem pointProd (m : i.matched k B r b) (w : Shape n) :
    (∏ j ∈ i.own, i.point B w j) = i.pathFee B * bits w i.endSet := by
  obtain ⟨a,c⟩ := closed m
  have sub : i.last.early ∪ i.last.late ⊆ i.own := by
    obtain ⟨_,_,_,u⟩ := m
    rcases u with ⟨_,_,link,_⟩|⟨_,eq,_⟩
    · rw [own,link.total]
      exact subset_union_right
    rw [own,eq]
  have ends : i.endSet ⊆ i.own := by
    rw [c.endEq]
    rw [c.fin.total] at sub
    exact Subset.trans subset_union_right sub
  simp only [point,prod_mul_distrib,i.last.pointProd c.fin.physical sub,
    onProd ends,pathFee]
  obtain ⟨_,_,_,u⟩ := m
  rcases u with ⟨rfl,phy,_⟩|⟨rfl,_⟩
  · simp only [if_true,i.first.pointProd phy (show i.first.early ∪ i.first.late ⊆ i.own from
      Subset.refl _)]
    rfl
  simp [bits,roleMass]

def RoleBound (k : Fin 3) (n B : ℕ) :=
  ∀ (i : Itinerary n) (bs : List Bool) (w : Shape n) (j : Fin n), j ∈ i.own →
    ∀ D : Finset Role, (∀ a ∈ D, ∃ v, i.extendsEnd k B bs v w ∧ v.2 j = a) →
      ∑ a ∈ D, roleMass a ≤ i.point B w j

theorem singleOfRoles (roles : RoleBound k n B) : SingleBound k n B := by
  intro i bs w e h
  obtain ⟨r,b,_,m,_⟩ := h
  exact ⟨i.point B w,fun j _ => i.pointNN B w j,(i.pointProd m w).le,roles i bs w⟩

#print axioms singleOfRoles
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
