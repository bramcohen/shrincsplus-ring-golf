import Alias29ContactsGuard

namespace Short2755.Primary.RootGame.Alias29.Contacts.Masks
open Finset
open scoped Classical
noncomputable section

/-- Four requirements suffice by distributing R over the two children. -/
def supplies (a b : End) (i : Fin 4) : Prop :=
  if i=0 then GuardS a b else if i=1 then GuardT a b
  else GuardR a b ∨ GuardX a b (decide (i=3))

variable {H : Type} (a : H → End) (b : End)
theorem splitGuard : Guard a b ↔ ∀ i : Fin 4, ∃ h, supplies (a h) b i := by
  constructor
  · rintro ⟨s,t,k⟩ i
    unfold supplies
    split
    · exact s
    split
    · exact t
    rcases k with ⟨h,e⟩|e
    · exact ⟨h,Or.inl e⟩
    · obtain ⟨h,f⟩ := e (decide (i=3))
      exact ⟨h,Or.inr f⟩
  · intro p
    refine ⟨?_,?_,?_⟩
    · simpa [supplies] using p 0
    · simpa [supplies] using p 1
    by_cases r : ∃ h, GuardR (a h) b
    · exact Or.inl r
    right
    intro v
    obtain ⟨h,e⟩ := p (if v then 3 else 2)
    refine ⟨h,?_⟩
    have n : ¬GuardR (a h) b := fun k => r ⟨h,k⟩
    cases v <;> simpa [supplies,n] using e

def ind (P : Prop) : ℚ := if P then 1 else 0
theorem allProduct {I : Type} [Fintype I] (P : I → Prop) :
    ind (∀ i, P i) = ∏ i, ind (P i) := by
  by_cases k : ∀ i, P i
  · simp [ind,k]
  rw [ind,if_neg k]
  push Not at k
  obtain ⟨i,h⟩ := k
  exact (prod_eq_zero (mem_univ i) (show ind (P i)=0 from if_neg h)).symm

abbrev Mask := Fin 4 → Bool
def pick (d : Bool) (v : ℚ) := if d then v else 1
def sign (m : Mask) : ℚ := ∏ i, pick (m i) (-1)
def silent (a b : End) (m : Mask) : ℚ :=
  ∏ i, pick (m i) (ind (¬supplies a b i))

variable [Fintype H]
theorem required (i : Fin 4) :
    ind (∃ h, supplies (a h) b i) = 1 - ∏ h, ind (¬supplies (a h) b i) := by
  rw [←allProduct]
  by_cases g : ∃ h, supplies (a h) b i
  · have q : ¬∀ h, ¬supplies (a h) b i := not_forall_not.mpr g
    simp [ind,g,q]
  · have q : ∀ h, ¬supplies (a h) b i := not_exists.mp g
    simp [ind,q]

theorem signedExpansion :
    ind (Guard a b) = ∑ m : Mask, sign m * ∏ h, silent (a h) b m := by
  rw [splitGuard,allProduct]
  simp_rw [required]
  let f := fun (i : Fin 4) (v : Bool) => pick v (-1) *
    ∏ h, pick v (ind (¬supplies (a h) b i))
  have stage (i : Fin 4) :
      1 - ∏ h, ind (¬supplies (a h) b i) = ∑ v : Bool, f i v := by
    simp [f,pick];ring
  simp_rw [stage]
  rw [Fintype.prod_sum f]
  refine sum_congr rfl (fun m _ => ?_)
  unfold f sign silent
  rw [prod_mul_distrib,prod_comm (s:=univ) (t:=univ)]
  
/- Product averaging over labelled occurrences, allowing each helper its
own probability weights. Finite support may include repeated end records. -/
variable [DecidableEq H] {I : Type} [Fintype I] (μ : H → I → ℚ) (g : H → I → End)
def average (f : (H → End) → ℚ) : ℚ :=
  ∑ t : H → I, (∏ h,μ h (t h)) * f (fun h => g h (t h))

theorem avgProduct (f : End → ℚ) :
    average μ g (fun a => ∏ h, f (a h)) = ∏ h, ∑ j, μ h j * f (g h j) := by
  unfold average
  rw [Fintype.prod_sum (fun h j => μ h j * f (g h j))]
  simp only [prod_mul_distrib]

theorem mean :
    average μ g (fun a => ind (Guard a b)) =
      ∑ m : Mask, sign m * ∏ h, ∑ j, μ h j * silent (g h j) b m := by
  unfold average
  simp_rw [signedExpansion,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun m _ => ?_)
  rw [←avgProduct μ g (fun a => silent a b m)]
  unfold average
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem avgSum {J : Type} [Fintype J] (f : J → (H → End) → ℚ) :
    average μ g (fun a => ∑ j, f j a) = ∑ j, average μ g (f j) := by
  unfold average
  simp only [mul_sum]
  rw [sum_comm]

theorem avgScale (c : ℚ) (f : (H → End) → ℚ) :
    average μ g (fun a => c * f a) = c * average μ g f := by
  unfold average
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

/-- Two targets on one helper realization. The per-helper avoidance uses
the union of both masks before taking the product over helpers. -/
theorem paired (c : End) :
    average μ g (fun a => ind (Guard a b) * ind (Guard a c)) =
      ∑ m : Mask, ∑ n : Mask, sign m * sign n *
        ∏ h, ∑ j, μ h j * (silent (g h j) b m * silent (g h j) c n) := by
  simp_rw [signedExpansion,sum_mul,mul_sum]
  rw [avgSum]
  apply sum_congr rfl
  intro m _
  rw [avgSum]
  apply sum_congr rfl
  intro n _
  simp_rw [mul_mul_mul_comm (sign m) _ (sign n),←prod_mul_distrib]
  rw [avgScale,avgProduct μ g (fun y => silent y b m * silent y c n)]

def avoids (x y : End) (m : Mask) : Prop :=
  ∀ i, m i = true → ¬supplies x y i

theorem silentEq (x y : End) (m : Mask) : silent x y m = ind (avoids x y m) := by
  unfold silent avoids
  rw [allProduct]
  apply prod_congr rfl
  intro i _
  cases d : m i <;> simp [pick,ind]

theorem unionEq (x y z : End) (m n : Mask) :
    silent x y m * silent x z n = ind (avoids x y m ∧ avoids x z n) := by
  rw [silentEq,silentEq]
  by_cases a : avoids x y m <;> by_cases b : avoids x z n <;> simp [ind,a,b]

theorem outside {x y : End} (m : Mask) (e : ¬Support ((x.x.val : ℤ)-y.x.val)) :
    silent x y m = 1 := by
  rw [silentEq]
  apply if_pos
  intro i _ h
  apply e;apply touchSupport;apply affectsTouch
  unfold supplies at h
  split at h
  · exact Or.inr (Or.inl h)
  split at h
  · exact Or.inr (Or.inr (Or.inl h))
  rcases h with r|r
  · exact Or.inl r
  · exact Or.inr (Or.inr (Or.inr ⟨_,r⟩))

variable {T : Type} [Fintype T] (ρ : T → ℚ) (target : T → End)

def pass (a : H → End) : ℚ := ∑ i, ρ i * ind (Guard a (target i))

theorem firstMoment :
    average μ g (pass ρ target) =
      ∑ i, ρ i * ∑ m : Mask, sign m * ∏ h, ∑ j, μ h j * silent (g h j) (target i) m := by
  unfold pass
  rw [avgSum]
  apply sum_congr rfl
  intro i _
  rw [avgScale,mean]

theorem secondMoment :
    average μ g (fun a => (pass ρ target a)^2) =
      ∑ i, ∑ k, ρ i * ρ k * ∑ m : Mask, ∑ n : Mask, sign m * sign n *
        ∏ h, ∑ j, μ h j * ind (avoids (g h j) (target i) m ∧ avoids (g h j) (target k) n) := by
  simp_rw [sq,pass,sum_mul,mul_sum]
  rw [avgSum]
  apply sum_congr rfl
  intro i _
  rw [avgSum]
  apply sum_congr rfl
  intro k _
  simp_rw [mul_mul_mul_comm (ρ i) _ (ρ k)]
  rw [avgScale,paired]
  simp_rw [unionEq,mul_sum]

#print axioms signedExpansion
#print axioms firstMoment
#print axioms secondMoment
#print axioms outside
end
end Short2755.Primary.RootGame.Alias29.Contacts.Masks
