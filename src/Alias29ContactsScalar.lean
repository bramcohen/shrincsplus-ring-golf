import Alias29ContactsReplace
namespace Short2755.Primary.RootGame.Alias29.Contacts.Masks
open Finset
open scoped Classical
noncomputable section

variable {U : Type} [Fintype U] [Nonempty U]
variable (g : Site → U → End)

def hitsAt (P : End → Prop) (s : Site) : ℕ :=
  (univ.filter (fun i => ¬ P (g s i))).card

def cost (x : Site) (P : End → Prop) (α p : ℚ) :=
  1 - (α*(hitsAt g P x : ℚ) + p*∑ s ∈ univ.erase x, (hitsAt g P s : ℚ)) / Fintype.card U

def perColumn (w : Site → ℚ) (i : Site × U) := w i.1 / Fintype.card U

theorem singleSite (w : Site → ℚ) (P : End → Prop) (s : Site) :
    ∑ i, perColumn w (s,i) * ind (P (g s i)) =
      w s - w s * (hitsAt g P s : ℚ) / Fintype.card U := by
  have id (i : U) : ind (P (g s i)) = 1 - if ¬P (g s i) then (1:ℚ) else 0 := by
    by_cases c : P (g s i) <;> simp [ind,c]
  unfold perColumn hitsAt
  simp_rw [id,←mul_sum,sum_sub_distrib,←sum_filter,sum_const,card_univ,nsmul_eq_mul,mul_one]
  have c : (Fintype.card U : ℚ) ≠ 0 := by positivity
  field_simp


def Flat (w : Site → ℚ) (x : Site) (p : ℚ) : Prop :=
  ∑ s,w s = 1 ∧ ∀ s, s≠x → Support ((s.val : ℤ)-x.val) → w s=p

theorem compress (w : Site → ℚ) (x : Site) (p : ℚ) (flat : Flat w x p)
    (P : End → Prop) (quiet : ∀ s, ¬Support ((s.val : ℤ)-x.val) → ∀ i, P (g s i)) :
    ∑ i : Site × U, perColumn w i * ind (P (g i.1 i.2)) = cost g x P (w x) p := by
  rw [Fintype.sum_prod_type]
  simp_rw [singleSite]
  rw [sum_sub_distrib,flat.1,←sum_div,←add_sum_erase _ _ (mem_univ x)]
  unfold cost
  rw [mul_sum]
  refine congrArg (fun z : ℚ => 1 - (w x * (hitsAt g P x : ℚ) + z) / Fintype.card U) ?_
  apply sum_congr rfl
  intro s hs
  by_cases supp : Support ((s.val : ℤ)-x.val)
  · rw [flat.2 s (mem_erase.mp hs).1 supp]
  · simp [hitsAt,quiet s supp]

omit [Fintype U] [Nonempty U] in
theorem quietOne (site : ∀ s i, (g s i).x=s) (b : End) (m : Mask) (s : Site)
    (e : ¬Support ((s.val : ℤ)-b.x.val)) (i : U) : avoids (g s i) b m := by
  intro j _ w
  apply e
  rw [←site s i]
  exact touchSupport (affectsTouch (suppliesAffects w))

theorem one (site : ∀ s i, (g s i).x=s) (b : End) (m : Mask)
    (w : Site → ℚ) (p : ℚ) (flat : Flat w b.x p) :
    ∑ i : Site × U, perColumn w i * silent (g i.1 i.2) b m =
      cost g b.x (fun a => avoids a b m) (w b.x) p := by
  simp_rw [silentEq]
  exact compress g w b.x p flat (fun a => avoids a b m) (quietOne g site b m)

theorem two (site : ∀ s i, (g s i).x=s) (b c : End) (same : c.x=b.x) (m n : Mask)
    (w : Site → ℚ) (p : ℚ) (flat : Flat w b.x p) :
    ∑ i : Site × U, perColumn w i * ind (avoids (g i.1 i.2) b m ∧ avoids (g i.1 i.2) c n) =
      cost g b.x (fun a => avoids a b m ∧ avoids a c n) (w b.x) p := by
  refine compress g w b.x p flat (fun a => avoids a b m ∧ avoids a c n) ?_
  intro s e i
  exact ⟨quietOne g site b m s e i,quietOne g site c n s (by rw [same];exact e) i⟩

#print axioms one
#print axioms two
end
end Short2755.Primary.RootGame.Alias29.Contacts.Masks
