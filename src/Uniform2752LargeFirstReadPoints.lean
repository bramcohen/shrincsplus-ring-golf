import Uniform2752LargeFirstReadOffsets
import Uniform2752LargeFirstAllocation

/-! The point requests within a record are distinguished by the
pair of their date and label. Guard offsets can repeat. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Refresh
open Finset Contacts Donor UnionLaw
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

abbrev Points (M : Type) (A : Finset (ℕ × ℕ)) (h : ℕ) := M ⊕ ↥A ⊕ Fin h

variable {M : Type} {A : Finset (ℕ × ℕ)} {q h : ℕ} (w : Path) (p : Tapes (Fin q))
    (date : M → ℕ) (e : M ↪ Fin q) (f : A → Fin q) (g : Fin h → Fin q)
    (δ : Fin h → Shift)

def pointDate (date : M → ℕ) : Points M A h → ℕ :=
  Sum.elim date (Sum.elim (fun z => z.val.1) (fun _ => 44))

def pointLabel : Points M A h → Fin q := Sum.elim e (Sum.elim f g)

theorem point_unique (inj : Function.Injective g) (ord : consistent A f)
    (clear : ∀ j, (date j,(p.pos (e j) (date j)).val) ∉ A)
    (outside : ∀ j, date j = 44 → ∀ i, e j ≠ g i)
    (safe : ∀ u : A, u.val.1 = 44 → ∀ i, f u ≠ g i)
    (hit : realizes p A f) (u v : Points M A h)
    (same : pointDate date u = pointDate date v) (eq : pointLabel e f g u = pointLabel e f g v) :
    u = v := by
  have sep (j : M) (r : A) (t : date j = r.val.1) : e j ≠ f r := by
    intro a
    apply clear j
    rw [a,t,hit r]
    exact r.property
  rcases u with j|r|i <;> rcases v with k|s|l
  · exact congrArg Sum.inl (e.injective eq)
  · exact (sep j s same eq).elim
  · exact (outside j same l eq).elim
  · exact (sep k r same.symm eq.symm).elim
  · rw [ord r s same eq]
  · exact (safe r same l eq).elim
  · exact (outside k same.symm i eq.symm).elim
  · exact (safe s same.symm i eq.symm).elim
  rw [show i = l from inj eq]

theorem point_distant
    (marks : ∀ j, distant w (date j) (p.pos (e j) (date j)).val)
    (ord : ∀ u : A, distant w u.val.1 u.val.2)
    (shift : ∀ i, p.pos (g i) 44 - w.site 44 = 0 + siteOf (δ i))
    (hit : realizes p A f) (u : Points M A h) :
    distant w (pointDate date u) (p.pos (pointLabel e f g u) (pointDate date u)).val := by
  rcases u with j|r|i
  · exact marks j
  · change distant w r.val.1 (p.pos (f r) r.val.1).val
    rw [hit r]
    exact ord r
  exact guard_distant _ _ _ (shift i)

#print axioms point_unique
#print axioms point_distant
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Refresh
