import Uniform2754CallsGather
import Uniform2754CallsOwner

/-! Whole private forest at a fixed position, conditional on the eight
row-two inputs per owner. Disjointness includes different positions. -/
namespace Uniform2754.Calls.Wire
open ShrincsGolfCandidate.Match
open Alias29.Shortage (Ans)
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 350000
set_option exponentiation.threshold 600

def parent (x : Ring) :=
  (if x.row = 0 then x.site.val else x.site.val/2)/2

theorem belongs {p o k} (h : bothRegion p o k) :
    ∃ x : Ring, x.p = p ∧ parent x = o.val ∧ x.packet = k.val := by
  rcases h with h|h
  all_goals
    obtain ⟨x,hp,i,e⟩ := half_loc h
    refine ⟨x,hp,?_,e⟩
    rw [parent,i]
    simp [sub] <;> omega

theorem owner_unique {p q o t k} (a : ownerRegion p o k) (b : ownerRegion q t k) :
    p = q ∧ o = t := by
  rcases a with a|⟨x,hx,ox,ex⟩ <;> rcases b with b|⟨y,hy,ty,ey⟩
  · obtain ⟨x,hx,ox,ex⟩ := belongs a
    obtain ⟨y,hy,ty,ey⟩ := belongs b
    have e := Ring.unique (ex.trans ey.symm)
    subst y
    exact ⟨hx.symm.trans hy, Fin.ext (ox.symm.trans ty)⟩
  · obtain ⟨x,_,_,ex⟩ := belongs a
    exact False.elim (separate x y (ex.trans ey.symm))
  · obtain ⟨y,_,_,ey⟩ := belongs b
    exact False.elim (separate y x (ey.trans ex.symm))
  · have e := Root.unique (ex.trans ey.symm)
    subst y
    exact ⟨hx.symm.trans hy,ox.symm.trans ty⟩

variable (w : Width) (p : Position)

theorem shape_matches :
    let h := Shp.join 0 (HSize w) (.tip 5) (.tip 5)
    Owner.ownerShape (w.row+3) = Shp.join 0 (rootCount w) h h ∧
    w.owners = 2^(w.row+3) := by
  cases w <;> exact ⟨rfl,rfl⟩

abbrev Inputs (w : Width) := Fin w.owners → Base × Base
abbrev Forest (w : Width) := Fin w.owners → Both w × (Fin (rootCount w) → Ans)

theorem width_le : w.owners ≤ 64 := by cases w <;> decide

def forestRegion (k : Packet) :=
  ∃ i : Fin w.owners, ownerRegion p (i.castLE (width_le w)) k

private def changeEnum {A : Type} {a b : Fintype A} {D : Packet → Prop}
    (r : @Reader Packet Ans A _ _ _ a D) : @Reader Packet Ans A _ _ _ b D :=
  ⟨@Reader.get _ _ _ _ _ _ a _ r, @Reader.localRead _ _ _ _ _ _ a _ r,
   by
    have e : a = b := Subsingleton.elim _ _
    subst b
    exact @Reader.law _ _ _ _ _ _ a _ r⟩

def forest (x : Inputs w) : Reader Packet Ans (Forest w) (forestRegion w p) := by
  have g := Reader.gather (fun i : Fin w.owners => ownerRegion p (i.castLE (width_le w)))
    (fun i => owner w p _ (x i).1 (x i).2)
    (fun _ _ _ a b => Fin.castLE_injective (width_le w) (owner_unique a b).2)
  -- The product and function-space enumerations of Forest coincide.
  exact changeEnum g

theorem forest_get (x : Inputs w) (h : Packet → Ans) (i : Fin w.owners) :
    (forest w p x).get h i =
      (owner w p (i.castLE (width_le w)) (x i).1 (x i).2).get h := rfl

theorem forest_law (x : Inputs w) (F : Forest w → ℝ) :
    (𝔼 h, F ((forest w p x).get h)) = 𝔼 a, F a :=
  (forest w p x).law F

theorem positions {w v : Width} {p q : Position} (ne : p ≠ q) (k : Packet)
    (a : forestRegion w p k) (b : forestRegion v q k) : False := by
  obtain ⟨_,ha⟩ := a
  obtain ⟨_,hb⟩ := b
  exact ne (owner_unique ha hb).1

#print axioms forest_get
#print axioms forest_law
#print axioms positions
end
end Uniform2754.Calls.Wire
