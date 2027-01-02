import Alias29ContactsKeys
import Alias29ContactsGuardLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
section
open Finset Contacts Contacts.Masks PhysicalRanks
open scoped Classical
section
/-- The four first-turn profiles on sites 512,513 can be permuted onto
the four profiles on −513,−512. The fourth profile supplies no atom. -/
private theorem sameAtoms (w z : GuardWord) (u v b : Bool) (i : Fin 4) :
    let t : End := ⟨0,u,v,z⟩
    (supplies ⟨512,false,b,w⟩ t i ↔ supplies ⟨1536,true,b,w⟩ t i) ∧
    (supplies ⟨512,true,b,w⟩ t i ↔ supplies ⟨1537,false,b,w⟩ t i) ∧
    (supplies ⟨513,false,b,w⟩ t i ↔ supplies ⟨1537,true,b,w⟩ t i) ∧
    (supplies ⟨513,true,b,w⟩ t i ↔ supplies ⟨1536,false,b,w⟩ t i) := by
  fin_cases i <;> cases u <;> cases v <;> cases b <;>
    simp +decide [supplies,GuardS,GuardT,GuardR,GuardX,Pair,End.mid,End.opp,End.leaf,End.sib]

def quiet (x : Site) (t : Column) (m : Mask) (s : Site) (c : Column) : ℚ :=
  silent (realize s c) (realize x t) m

theorem pairs (x : Site) (t : Column) (m : Mask) (b : Bool) (r : Rank) :
    let v := fun (s : Site) (u : Bool) => quiet x t m (x+s) (u,b,r)
    v 512 false = v 1536 true ∧ v 512 true = v 1537 false ∧
      v 513 false = v 1537 true ∧ v 513 true = v 1536 false := by
  have h (s : Site) (u : Bool) :
      quiet x t m (x+s) (u,b,r) = ind (avoids (realize s (u,b,r)) (realize 0 t) m) := by
    rw [quiet,silentEq]
    exact congrArg ind (propext (avoidsAdd x (realize s (u,b,r)) t m))
  have eq (s d : Site) (u v : Bool)
      (e : ∀ i, supplies (realize s (u,b,r)) (realize 0 t) i ↔
                  supplies (realize d (v,b,r)) (realize 0 t) i) :
      quiet x t m (x+s) (u,b,r) = quiet x t m (x+d) (v,b,r) := by
    rw [h,h]
    simp only [avoids,e]
  have E := sameAtoms (word r.1) (word t.2.2.1) t.1 t.2.1 b
  exact ⟨eq _ _ _ _ (fun i => (E i).1),eq _ _ _ _ (fun i => (E i).2.1),
    eq _ _ _ _ (fun i => (E i).2.2.1),eq _ _ _ _ (fun i => (E i).2.2.2)⟩

def quietSum (x : Site) (t : Column) (m : Mask) (s : Site) :=
  ∑ c : Column, quiet x t m s c

theorem balanced (x : Site) (t : Column) (m : Mask) :
    quietSum x t m (x+512) + quietSum x t m (x+513) =
    quietSum x t m (x+1536) + quietSum x t m (x+1537) := by
  unfold quietSum
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  obtain ⟨a,b,c,d⟩ := pairs x t m false r
  obtain ⟨e,f,g,h⟩ := pairs x t m true r
  dsimp only at a b c d e f g h
  rw [a,b,c,d,e,f,g,h]
  ring

#print axioms balanced
end

def shift (x : Site) (δ : ℚ) (s : Site) :=
  (if s=x+512 then δ else 0) + (if s=x+513 then δ else 0) -
  (if s=x+1536 then δ else 0) - (if s=x+1537 then δ else 0)

def shifted (x : Site) (a p δ : ℚ) (s : Site) := fill x a p s + shift x δ s

theorem shiftSum (x : Site) (δ : ℚ) (g : Site → ℚ) :
    (∑ s,shift x δ s * g s) =
      δ*(g (x+512) + g (x+513) - (g (x+1536) + g (x+1537))) := by
  unfold shift
  simp only [sub_mul,add_mul,sum_add_distrib,sum_sub_distrib,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,if_true]
  ring

theorem shiftedSum (x : Site) (a p δ : ℚ) : ∑ s, shifted x a p δ s = 1 := by
  have z := shiftSum x δ (fun _ => 1)
  simp only [mul_one,sub_self,mul_zero] at z
  unfold shifted
  rw [sum_add_distrib,fillSum,z,add_zero]

theorem shiftOff (x : Site) (δ : ℚ) (s : Site) (no : s ∉ regions x) :
    shift x δ s = 0 := by
  have e (d : Site) (h : d ∈ shifts) : s ≠ x+d := fun k =>
    no (mem_image.mpr ⟨d,h,k.symm⟩)
  simp [shift,e 512 (by decide),e 513 (by decide),e 1536 (by decide),e 1537 (by decide)]

theorem shiftPrice (x : Site) (a p δ : ℚ) (t : Column) (m : Mask) :
    (∑ i : Site × Column, perColumn (shifted x a p δ) i *
      silent (realize i.1 i.2) (realize x t) m) =
    Masks.cost realize x (fun v => avoids v (realize x t) m) a p := by
  have f := Masks.one realize (fun _ _ => rfl) (realize x t) m
    (fill x a p) p (fillFlat x a p)
  change (∑ i : Site × Column, perColumn (fill x a p) i *
      silent (realize i.1 i.2) (realize x t) m) =
    Masks.cost realize x (fun v => avoids v (realize x t) m) (fill x a p x) p at f
  rw [fillCenter] at f
  rw [←f,Fintype.sum_prod_type,Fintype.sum_prod_type]
  have h := shiftSum x δ (quietSum x t m)
  rw [balanced,sub_self,mul_zero] at h
  simp only [perColumn,shifted,add_div,add_mul,sum_add_distrib]
  have e : (∑ s, ∑ c : Column, shift x δ s / Fintype.card Column *
      silent (realize s c) (realize x t) m) = 0 := by
    simp only [div_mul_eq_mul_div,←sum_div,←mul_sum]
    exact (congrArg (fun y : ℚ => y / Fintype.card Column) h).trans (zero_div _)
  rw [e,add_zero]

structure Cap (x : Site) (w : Site → ℚ) (a p δ : ℚ) : Prop where
  pos : ∀ s, 0 ≤ w s
  total : ∑ s,w s = 1
  center : w x ≤ a
  other : ∀ s ∈ regions x, w s ≤ p + shift x δ s
  valid : a+6*p ≤ 1

namespace Cap
variable {x : Site} {w : Site → ℚ} {a p δ : ℚ}
theorem upper (h : Cap x w a p δ) (s : Site)
    (active : Support ((s.val:ℤ)-x.val)) : w s ≤ shifted x a p δ s := by
  rcases eq_or_ne s x with rfl|ne
  · rw [shifted,fillCenter,shiftOff _ _ _ (regionEnd _).1,add_zero]
    exact h.center
  have e := loc ne active
  have n : s ≠ x+1 := by rintro rfl; exact (regionEnd _).2 e
  simpa [shifted,fill,ne,e,n] using h.other s e

theorem positive (h : Cap x w a p δ) (s : Site) : 0 ≤ shifted x a p δ s := by
  by_cases e : s ∈ regions x
  · have n : s ≠ x+1 := by rintro rfl; exact (regionEnd _).2 e
    have m : s ≠ x := by rintro rfl; exact (regionEnd _).1 e
    simpa [shifted,fill,e,m,n] using (h.pos s).trans (h.other s e)
  rw [shifted,shiftOff _ _ _ e,add_zero,fill,if_neg e,add_zero]
  exact add_nonneg (ite_nonneg ((h.pos x).trans h.center) le_rfl)
    (ite_nonneg (by linarith [h.valid]) le_rfl)
end Cap

theorem price {H : Type} [Fintype H] [DecidableEq H] (x : Site) (w : H → Site → ℚ)
    (a p δ : H → ℚ) (b : ∀ h, Cap x (w h) (a h) (p h) (δ h)) :
    moment x w 1 ≤ singlePrice x a p := by
  let v := fun h => shifted x (a h) (p h) (δ h)
  have d : moment x w 1 ≤ moment x v 1 := by
    apply Masks.replacement
    · intro _; norm_num [PhysicalRanks.uniform]
    · intro h i; exact div_nonneg ((b h).pos i.1) (Nat.cast_nonneg _)
    · intro h i; exact div_nonneg ((b h).positive i.1) (Nat.cast_nonneg _)
    · intro h
      unfold draws v
      rw [drawSum,drawSum,(b h).total,shiftedSum]
    · intro h i t hit
      exact div_le_div_of_nonneg_right ((b h).upper i.1
        (touchSupport (affectsTouch hit))) (Nat.cast_nonneg _)
  refine d.trans_eq ?_
  unfold moment singlePrice
  simp only [pow_one]
  rw [Masks.firstMoment]
  refine sum_congr rfl fun i _ => congrArg _ ?_
  refine sum_congr rfl fun m _ => congrArg _ ?_
  exact prod_congr rfl fun h _ => shiftPrice x (a h) (p h) (δ h) i m

#print axioms price
end

open Finset Contacts PhysicalRanks
open scoped Classical
variable {X : Type}

/-- An unnormalised terminal quote for a family of partial trajectories. -/
structure Quote (p : X → Path) (S : Finset X) (x : Site) (M a r δ : ℚ) : Prop where
  mass : (S.card:ℚ) ≤ M
  center : (countSite p S x : ℚ) ≤ M*a
  side : ∀ s ∈ regions x, (countSite p S s : ℚ) ≤ M*(r + shift x δ s)
  valid : a+6*r ≤ 1

variable {p : X → Path} {S : Finset X} {x : Site} {M a r δ : ℚ}

theorem Quote.centered (mass : (S.card:ℚ) ≤ M)
    (loc : ∀ y ∈ S, (p y).site 44=x) : Quote p S x M 1 0 0 := by
  refine ⟨mass,?_,?_,by norm_num⟩
  · simpa [countSite,filter_true_of_mem loc] using mass
  intro s h
  have ne : x≠s := by rintro rfl; exact (regionEnd _).1 h
  have e : countSite p S s=0 := by
    rw [countSite,card_eq_zero,eq_empty_iff_forall_notMem]
    intro y hy
    exact ne ((loc y (mem_filter.mp hy).1).symm.trans (mem_filter.mp hy).2)
  simp [e,shift]

theorem Quote.pad (h : Quote p S x M a r δ) (hm : 0 < M) :
    Cap x (distribution p S M x) a r δ ∧
      ∀ s, (countSite p S s : ℚ) ≤ M * distribution p S M x s := by
  have spare : 0 ≤ 1 - S.card/M := sub_nonneg.mpr (div_le_one_of_le₀ h.mass hm.le)
  have rem (s : Site) : 0 ≤ (if s=x+1 then 1-S.card/M else 0) := ite_nonneg spare le_rfl
  refine ⟨⟨fun s => add_nonneg (div_nonneg (Nat.cast_nonneg _) hm.le) (rem s),?_,?_,?_,h.valid⟩,?_⟩
  · unfold distribution countSite
    rw [sum_add_distrib,←sum_div,←Nat.cast_sum,←card_eq_sum_card_fiberwise
      (f:=fun y => (p y).site 44) (fun _ _ => mem_univ _),sum_ite_eq',if_pos (mem_univ _)]
    ring
  · have e : x ≠ x+1 := by
      intro k
      exact (by decide : (0:Site) ≠ 1) (add_left_cancel ((add_zero _).trans k))
    rw [distribution,if_neg e,add_zero,div_le_iff₀ hm,mul_comm]
    exact h.center
  · intro s m
    have e : s ≠ x+1 := by rintro rfl; exact (regionEnd _).2 m
    rw [distribution,if_neg e,add_zero,div_le_iff₀ hm,mul_comm]
    exact h.side s m
  intro s
  rw [distribution,mul_add,mul_div_cancel₀ _ hm.ne']
  exact le_add_of_nonneg_right (mul_nonneg hm.le (rem s))

/-- Full terminal transfer. The target column is averaged once and every helper
has an independent fresh column after its trajectory has been selected. -/
theorem transfer {H : Type} [Fintype H] [DecidableEq H] [DecidableEq X]
    (p : X → Path) (S : H → Finset X) (x : Site) (M a r δ : H → ℚ)
    (h : ∀ j, Quote p (S j) x (M j) (a j) (r j) (δ j)) :
    (∑ y ∈ Fintype.piFinset S, momentAt x (sitesOf p y) 1) ≤
      (∏ j,M j) * singlePrice x a r := by
  have nn (j) := (Nat.cast_nonneg _).trans (h j).mass
  by_cases pos : ∀ j, 0 < M j
  · let W := fun j => distribution p (S j) (M j) x
    have q := price x W a r δ (fun j => ((h j).pad (pos j)).1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left q (prod_nonneg fun j _ => nn j))
    rw [countProjection p S (fun e => momentAt x e 1),momentEq,mul_sum]
    apply sum_le_sum
    intro e _
    rw [←mul_assoc,←prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => Nat.cast_nonneg _)
      (fun j _ => ((h j).pad (pos j)).2 (e j))) (momentPositive ..)
  push Not at pos
  obtain ⟨j,e⟩ := pos
  have z := le_antisymm e (nn j)
  have emp : S j = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero
    (by exact_mod_cast ((h j).mass.trans e)))
  have no : Fintype.piFinset S = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    have k := Fintype.mem_piFinset.mp hy j
    rw [emp] at k
    exact notMem_empty _ k
  rw [no,sum_empty,prod_eq_zero (mem_univ j) z,zero_mul]

#print axioms transfer
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
