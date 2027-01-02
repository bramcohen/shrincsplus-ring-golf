import Alias29ContactsMasks
namespace Short2755.Primary.RootGame.Alias29.Contacts.Masks
open Finset
open scoped Classical
noncomputable section
section
variable {I : Type} [Fintype I] [DecidableEq I] (p q : I → ℚ)

def common (i : I) := min (p i) (q i)
def surplus (i : I) := p i-common p q i
def deficit (i : I) := q i-common p q i
def leftover := ∑ i, surplus p q i
def move (i j : I) := (if i=j then common p q i else 0) +
    surplus p q i * deficit p q j / leftover p q

omit [Fintype I] [DecidableEq I] in
theorem high (i : I) : 0 ≤ surplus p q i := sub_nonneg.mpr (min_le_left _ _)
omit [Fintype I] [DecidableEq I] in
theorem low (i : I) : 0 ≤ deficit p q i := sub_nonneg.mpr (min_le_right _ _)
omit [DecidableEq I] in
theorem remPos : 0 ≤ leftover p q := sum_nonneg (fun i _ => high p q i)

theorem movePos (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (i j : I) :
    0 ≤ move p q i j := by
  have h : 0 ≤ common p q i := le_min (hp i) (hq i)
  apply add_nonneg
  · split <;> first | assumption | exact le_rfl
  · exact div_nonneg (mul_nonneg (high p q i) (low p q j)) (remPos p q)

omit [DecidableEq I] in
theorem balanced (e : ∑ i,p i = ∑ i,q i) :
    ∑ i,deficit p q i = leftover p q := by
  simp only [leftover,surplus,deficit,sum_sub_distrib,e]

theorem moveRow (e : ∑ i,p i = ∑ i,q i) (i : I) : ∑ j, move p q i j = p i := by
  unfold move
  rw [sum_add_distrib,←sum_div,←mul_sum,balanced p q e]
  have a : ∑ j : I, (if i=j then common p q i else 0) = common p q i := by simp
  rw [a]
  by_cases h : leftover p q = 0
  · have m := single_le_sum (f:=surplus p q) (fun i _ => high p q i) (mem_univ i)
    change surplus p q i ≤ leftover p q at m
    have t := high p q i
    rw [h] at m ⊢
    simp only [div_zero,add_zero]
    unfold surplus at m t
    linarith
  · rw [mul_div_cancel_right₀ _ h];unfold surplus;ring

theorem moveCol (e : ∑ i,p i = ∑ i,q i) (j : I) : ∑ i, move p q i j = q j := by
  unfold move
  rw [sum_add_distrib,←sum_div,←sum_mul]
  have a : ∑ i : I, (if i=j then common p q i else 0) = common p q j := by simp
  rw [a,mul_comm (∑ i,surplus p q i)]
  change common p q j + deficit p q j * leftover p q / leftover p q = _
  by_cases h : leftover p q = 0
  · have m := single_le_sum (f:=deficit p q) (fun i _ => low p q i) (mem_univ j)
    rw [balanced p q e,h] at m
    have t := low p q j
    rw [h];simp only [div_zero,add_zero]
    unfold deficit at m t
    linarith
  · rw [mul_div_cancel_right₀ _ h];unfold deficit;ring

theorem moveNZ (i j : I) (e : move p q i j ≠ 0) : i=j ∨ q i < p i := by
  by_cases a : i=j
  · exact Or.inl a
  right
  by_contra! n
  exact e (by simp [move,surplus,common,min_eq_left n,a])

variable {H J : Type} [Fintype H] [DecidableEq H] [Fintype J]
theorem project (μ : H → I → ℚ) (g : H → I → End)
    (ν : H → J → ℚ) (f : J → I)
    (e : ∀ h i, (∑ j, if f j=i then ν h j else 0) = μ h i) (F : (H → End) → ℚ) :
    average μ g F = average ν (fun h j => g h (f j)) F := by
  unfold average
  have u (t : H → I) : ∏ h, μ h (t h) =
      ∑ y : H → J, ∏ h, if f (y h)=t h then ν h (y h) else 0 := by
    rw [←Fintype.prod_sum (fun h j => if f j=t h then ν h j else 0)]
    simp_rw [e]
  simp_rw [u,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_eq_single (fun h => f (y h))]
  · simp
  · intro t _ ne
    have k : ∃ h, f (y h) ≠ t h := by
      by_contra! h
      exact ne (funext h).symm
    obtain ⟨h,r⟩ := k
    rw [prod_eq_zero (mem_univ h) (by simp [r]),zero_mul]
  · simp

theorem suppliesAffects {a b : End} {i : Fin 4} (e : supplies a b i) : Affects a b := by
  unfold supplies at e
  split at e
  · exact Or.inr (Or.inl e)
  split at e
  · exact Or.inr (Or.inr (Or.inl e))
  rcases e with r|r
  · exact Or.inl r
  · exact Or.inr (Or.inr (Or.inr ⟨_,r⟩))

/-- Move only irrelevant mass. The comparison precedes the signed expansion. -/
theorem replacement {T : Type} [Fintype T] (ρ : T → ℚ) (target : T → End)
    (μ ν : H → I → ℚ) (g : H → I → End) (d : ℕ)
    (tr : ∀ t, 0 ≤ ρ t) (hp : ∀ h i, 0 ≤ μ h i) (hq : ∀ h i, 0 ≤ ν h i)
    (balance : ∀ h, ∑ i,μ h i = ∑ i,ν h i)
    (active : ∀ h i t, Affects (g h i) (target t) → μ h i ≤ ν h i) :
    average μ g (fun a => (pass ρ target a)^d) ≤
    average ν g (fun a => (pass ρ target a)^d) := by
  let π (h : H) (z : I × I) := move (μ h) (ν h) z.1 z.2
  have fst (h : H) (i : I) : (∑ j, if Prod.fst j=i then π h j else 0) = μ h i := by
    rw [Fintype.sum_prod_type,sum_comm]
    simpa [π] using moveRow (μ h) (ν h) (balance h) i
  have snd (h : H) (i : I) : (∑ j, if Prod.snd j=i then π h j else 0) = ν h i := by
    rw [Fintype.sum_prod_type]
    simpa [π] using moveCol (μ h) (ν h) (balance h) i
  rw [project μ g π Prod.fst fst,project ν g π Prod.snd snd]
  apply sum_le_sum
  intro y _
  by_cases z : ∏ h,π h (y h) = 0
  · simp [z]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun h _ =>
    movePos (μ h) (ν h) (hp h) (hq h) _ _))
  apply pow_le_pow_left₀
  · exact sum_nonneg fun t _ => mul_nonneg (tr t) (by unfold ind;split <;> norm_num)
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (tr t)
  have mono : Guard (fun h => g h (y h).1) (target t) →
      Guard (fun h => g h (y h).2) (target t) := by
    rw [splitGuard,splitGuard]
    intro e i
    obtain ⟨h,f⟩ := e i
    have nz : π h (y h) ≠ 0 := fun u => z (prod_eq_zero (mem_univ h) u)
    rcases moveNZ (μ h) (ν h) _ _ nz with eq|lt
    · exact ⟨h,by simpa only [←eq] using f⟩
    · exact False.elim (lt.not_ge (active h _ t (suppliesAffects f)))
  unfold ind
  split
  · rename_i w;rw [if_pos (mono w)]
  · split <;> norm_num

#print axioms replacement
end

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
