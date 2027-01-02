import Alias29ContactsPhysical
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Contacts Contacts.Masks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
section
def uniform (_ : Column) : ℚ := 1/1020

theorem normalized (x : Site) (d : ℕ) :
    Masks.average (fun _ : Unit => uniform) (fun _ => realize x)
      (fun a => (pass uniform (realize x) a)^d) =
      (∑ a, (tally x a)^d : ℕ) / (1020:ℚ)^(d+1) := by
  have t (y : Unit → Column) :
      pass uniform (realize x) (fun h => realize x (y h)) = tally x (y ()) / (1020:ℚ) := by
    have e : (fun h => realize x (y h)) = (fun _ : Unit => realize x (y ())) := by
      funext h; cases h; rfl
    rw [e]
    unfold Masks.pass uniform tally
    push_cast
    rw [sum_div]
    refine sum_congr rfl (fun i _ => ?_)
    unfold ind
    split <;> ring
  unfold Masks.average
  simp_rw [t]
  let e : (Unit → Column) ≃ Column := ⟨fun f => f (),fun a _ => a,by intro f;funext i;cases i;rfl,by intro a;rfl⟩
  push_cast
  rw [sum_div]
  apply Fintype.sum_equiv e
  intro f
  change (∏ _ : Unit, (1:ℚ)/1020) * (↑(tally x (f ()))/1020)^d = (↑(tally x (f ())) : ℚ)^d / (1020:ℚ)^(d+1)
  rw [prod_const,card_univ,Fintype.card_unit,pow_one,pow_succ,div_pow]
  ring

theorem firstSingle (x : Site) :
    Masks.average (fun _ : Unit => uniform) (fun _ => realize x) (pass uniform (realize x)) =
      2320/(1020:ℚ)^2 := by
  have h := normalized x 1
  simp only [pow_one,firstCharge] at h
  exact h

theorem secondSingle (x : Site) :
    Masks.average (fun _ : Unit => uniform) (fun _ => realize x)
      (fun a => (pass uniform (realize x) a)^2) = 5640/(1020:ℚ)^3 := by
  rw [normalized,secondCharge]
  norm_num

variable {H : Type} [Fintype H] [DecidableEq H]
def draws (w : H → Site → ℚ) (h : H) : Site × Column → ℚ := perColumn (w h)
def decode (_ : H) (i : Site × Column) : End := realize i.1 i.2

def moment (x : Site) (w : H → Site → ℚ) (d : ℕ) :=
  Masks.average (draws w) decode (fun a => (pass uniform (realize x) a)^d)

def singlePrice (x : Site) (α p : H → ℚ) :=
  ∑ i : Column, uniform i * ∑ m : Mask, sign m *
    ∏ h, Masks.cost realize x (fun a => avoids a (realize x i) m) (α h) (p h)
def pairPrice (x : Site) (α p : H → ℚ) :=
  ∑ i : Column, ∑ j : Column, uniform i * uniform j * ∑ m : Mask, ∑ n : Mask, sign m * sign n *
    ∏ h, Masks.cost realize x (fun a => avoids a (realize x i) m ∧ avoids a (realize x j) n) (α h) (p h)

theorem firstFlat (x : Site) (w : H → Site → ℚ) (p : H → ℚ)
    (flat : ∀ h, Flat (w h) x (p h)) :
    moment x w 1 = singlePrice x (fun h => w h x) p := by
  unfold moment
  simp only [pow_one]
  rw [Masks.firstMoment]
  unfold singlePrice
  refine sum_congr rfl fun i _ => congrArg _ ?_
  refine sum_congr rfl fun m _ => congrArg _ ?_
  apply prod_congr rfl
  intro h _
  exact Masks.one realize (fun _ _ => rfl) (realize x i) m (w h) (p h) (flat h)

theorem secondFlat (x : Site) (w : H → Site → ℚ) (p : H → ℚ)
    (flat : ∀ h, Flat (w h) x (p h)) :
    moment x w 2 = pairPrice x (fun h => w h x) p := by
  rw [moment,Masks.secondMoment]
  unfold pairPrice
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg _ ?_
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => congrArg _ ?_
  apply prod_congr rfl
  intro h _
  exact Masks.two realize (fun _ _ => rfl) (realize x i) (realize x j) rfl m n (w h) (p h) (flat h)

#print axioms firstSingle
#print axioms secondSingle
#print axioms firstFlat
#print axioms secondFlat
end

def shifts : Finset Site := {512,1537,513,1536,1024,1025}
def regions (x : Site) := shifts.image (fun d => x+d)

theorem loc {s x : Site} (ne : s ≠ x)
    (a : Support ((s.val : ℤ)-x.val)) : s ∈ regions x := by
  obtain ⟨d,h,e⟩ := a
  unfold Geometry.same at e
  have n : s.val ≠ x.val := fun eq => ne (Fin.ext eq)
  apply mem_image.mpr
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · refine ⟨512,by decide,?_⟩; apply Fin.ext; rw [Fin.val_add]; norm_num; omega
  · refine ⟨1537,by decide,?_⟩; apply Fin.ext; rw [Fin.val_add]; norm_num; omega
  · refine ⟨513,by decide,?_⟩; apply Fin.ext; rw [Fin.val_add]; norm_num; omega
  · refine ⟨1536,by decide,?_⟩; apply Fin.ext; rw [Fin.val_add]; norm_num; omega
  · refine ⟨1024,by decide,?_⟩; apply Fin.ext; rw [Fin.val_add]; norm_num; omega
  · refine ⟨1025,by decide,?_⟩; apply Fin.ext; rw [Fin.val_add]; norm_num; omega

theorem regionSize (x : Site) : (regions x).card = 6 := by
  rw [regions,card_image_of_injective _ (add_right_injective x)]
  decide

theorem regionEnd (x : Site) : x ∉ regions x ∧ x+1 ∉ regions x := by
  have b : (0:Site) ∉ shifts ∧ (1:Site) ∉ shifts := by decide
  constructor
  · intro h
    obtain ⟨i,m,e⟩ := mem_image.mp h
    exact b.1 ((add_left_cancel (e.trans (add_zero x).symm)) ▸ m)
  · intro h
    obtain ⟨i,m,e⟩ := mem_image.mp h
    exact b.2 ((add_left_cancel e) ▸ m)

/-- Fill the six active noncentral sites, depositing the balance outside support. -/
def fill (x : Site) (a p : ℚ) (s : Site) :=
  (if s=x then a else 0) + (if s ∈ regions x then p else 0) +
  (if s=x+1 then 1-a-6*p else 0)

theorem fillSum (x : Site) (a p : ℚ) : ∑ s, fill x a p s = 1 := by
  unfold fill
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,regionSize]
  simp

theorem fillCenter (x : Site) (a p : ℚ) : fill x a p x = a := by
  have ne : x ≠ x+1 := by
    intro e
    have t : (0:Site)=1 := add_left_cancel ((add_zero x).trans e)
    exact (by decide : (0:Site)≠1) t
  simp [fill,(regionEnd x).1,ne]

theorem fillFlat (x : Site) (a p : ℚ) : Flat (fill x a p) x p := by
  refine ⟨fillSum x a p,?_⟩
  intro s ne supp
  have m := loc ne supp
  have n : s ≠ x+1 := by rintro rfl; exact (regionEnd _).2 m
  simp [fill,m,ne,n]

structure Bounds (x : Site) (w : Site → ℚ) (a p : ℚ) : Prop where
  pos : ∀ s, 0 ≤ w s
  total : ∑ s, w s = 1
  center : w x ≤ a
  other : ∀ s ∈ regions x, w s ≤ p
  valid : a+6*p ≤ 1

theorem fillPositive {x : Site} {w : Site → ℚ} {a p : ℚ}
    (b : Bounds x w a p) (s : Site) : 0 ≤ fill x a p s := by
  have ha := (b.pos x).trans b.center
  have hp := (b.pos (x+512)).trans (b.other _ (mem_image.mpr ⟨512,by decide,rfl⟩))
  have h := b.valid
  unfold fill
  split_ifs <;> linarith

theorem drawSum (w : Site → ℚ) : ∑ i : Site × Column, perColumn w i = ∑ s,w s := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  simp only [perColumn,sum_const,card_univ,cardColumn,nsmul_eq_mul]
  norm_num
  ring

variable {H : Type} [Fintype H] [DecidableEq H]
theorem dominates (x : Site) (w : H → Site → ℚ) (a p : H → ℚ)
    (b : ∀ h, Bounds x (w h) (a h) (p h)) (d : ℕ) :
    moment x w d ≤ moment x (fun h => fill x (a h) (p h)) d := by
  apply Masks.replacement
  · intro _;norm_num [uniform]
  · intro h i;exact div_nonneg ((b h).pos i.1) (Nat.cast_nonneg _)
  · intro h i;exact div_nonneg (fillPositive (b h) i.1) (Nat.cast_nonneg _)
  · intro h
    unfold draws
    rw [drawSum,drawSum,(b h).total,fillSum]
  · intro h i t hit
    have supp : Support ((i.1.val : ℤ)-x.val) := touchSupport (affectsTouch hit)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    change w h i.1 ≤ fill x (a h) (p h) i.1
    by_cases eq : i.1=x
    · rw [eq,fillCenter]; exact (b h).center
    · rw [(fillFlat x (a h) (p h)).2 i.1 eq supp]
      exact (b h).other _ (loc eq supp)

theorem boundsBoth (x : Site) (w : H → Site → ℚ) (a p : H → ℚ)
    (b : ∀ h, Bounds x (w h) (a h) (p h)) :
    moment x w 1 ≤ singlePrice x a p ∧ moment x w 2 ≤ pairPrice x a p := by
  have h := dominates x w a p b
  constructor
  · have e := h 1
    rw [firstFlat x _ p (fun i => fillFlat x (a i) (p i))] at e
    simpa only [fillCenter] using e
  · have e := h 2
    rw [secondFlat x _ p (fun i => fillFlat x (a i) (p i))] at e
    simpa only [fillCenter] using e

#print axioms boundsBoth
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
