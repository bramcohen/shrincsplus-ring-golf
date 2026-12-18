import Uniform2754OutsideTripleMandatoryPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Mandatory
open Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

variable {j n s c : ℕ} {x : ℤ} {p w : Path}
    {k : Fin 3} {r : Ticket} {a : Bucket n} {v : Names n}

/-- At any of the eight slots just before the failed subtree, a named
marker can be neither an arriving alias nor a continuing center. -/
theorem early (m : marked w p j c x) (hc : c ≤ 1)
    (lo : j+1 ≤ s+8) (hi : s ≤ j) :
    p.site s ≠ w.site s ∧ ¬ AliasSite (p.site s) (w.site s) := by
  constructor
  · intro e
    have b := center w hi (show (unitTape p).pos () s=w.site s from e) m
    omega
  intro h
  apply (show ¬ 9 ≤ j+1+c-(s+1) by omega)
  apply wide hi hc _ m
  change ∃ g : ℤ, -2 ≤ g ∧ g ≤ 2 ∧ Geometry.same g
      (((p.site (s+1)).val:ℤ)-(w.site (s+1)).val)
  rw [p.follows,w.follows]
  rcases h with h|h
  · refine ⟨((p.dir s).toNat:ℤ) - (w.dir s).toNat - (1:ℤ),?_⟩
    cases ep : p.dir s <;> cases ew : w.dir s <;> simp [Geometry.same,step] at h ⊢ <;> omega
  refine ⟨((p.dir s).toNat:ℤ) - (w.dir s).toNat + (1:ℤ),?_⟩
  cases ep : p.dir s <;> cases ew : w.dir s <;> simp [Geometry.same,step] at h ⊢ <;> omega

theorem reserved (h : pins j k a r v) (lo : j+1 ≤ s+8) (hi : s ≤ j) (i : Fin 3) :
    (Event.path k (a (v.2 i))).site s ≠ (Event.path k r).site s ∧
    ¬ AliasSite ((Event.path k (a (v.2 i))).site s) ((Event.path k r).site s) := by
  have use (c : ℕ) (x : ℤ) (hc : c ≤ 1)
      (m : (firstFrame k r j).marker (Event.tapes k a) (j+1) c x (v.2 i)) :=
    early (w:=Event.path k r) (p:=Event.path k (a (v.2 i))) (x:=x) (c:=c) m hc lo hi
  fin_cases i
  · exact use _ _ (shapes v.1).1 h.2.1
  · exact use _ _ (le_refl _) h.2.2.1
  exact use _ _ (shapes v.1).2.1 h.2.2.2

theorem disjoint (h : pins j k a r v) (lo : j+1 ≤ s+8) (hi : s ≤ j)
    (i : Fin 3) (b d : Bool) :
    step ((Event.path k (a (v.2 i))).site s) b ≠ step ((Event.path k r).site s) d := by
  intro e
  obtain ⟨m,n⟩ := reserved h lo hi i
  exact n (aliasNeeded m e)

#print axioms early
#print axioms reserved
#print axioms disjoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Mandatory
