import Uniform2754OutsideTripleRepairIID
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Tensor Returns Cover Paths PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

theorem terminal_upper (k : Fin 3) {t : ℕ} {d : ℕ} (ht : t ≤ 33+d) (hd : d ≤ 4) (S : Finset Ticket)
    (loc : ∀ x ∈ S, ∀ y ∈ S, (Event.path k x).site t = (Event.path k y).site t)
    (z : Site) (last : ∀ x ∈ S, (Event.path k x).site 44 = z) :
    (S.card : ℚ) ≤ siteBudget k t * 2^d / 2048 := by
  have h := ticket_site k (by omega : t ≤ 44) S loc
  have nn := sparseNonneg _ h
  rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · rw [card_empty,Nat.cast_zero]
    positivity
  have u := Partial.pin h (Subset.refl S) (by omega : t ≤ 44) le_rfl
    (fun y hy => loc y hy x hx) last S (Subset.refl S)
    (fun _ _ _ _ => ⟨rfl,fun i lo hi => False.elim (by omega)⟩)
  rw [Nat.sub_self,pow_zero,mul_one] at u
  refine u.trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ nn
  rw [Partial.siteRate,div_le_div_iff₀ (by positivity) (by norm_num)]
  have v := Nat.mul_le_mul_left (2^d) (ceilingPower (show 11-d ≤ 44-t by omega) (by omega))
  rw [←mul_assoc,mul_comm _ (ceiling _),mul_assoc,←pow_add,show d+(11-d)=11 by omega,
    show (2:ℕ)^11 = 2048 by decide] at v
  exact_mod_cast v

set_option linter.constructorNameAsVariable false in
/-- Use the upper count from flattening owners and 44 bits on all other sites.
The rounding loss on 2048 complementary sites still fits the 1/(2049 + 1/4096) floor. -/
theorem terminal_lower (k : Fin 3) (z : Site) :
    (Fintype.card Ticket : ℚ) / (2049 + 1/4096) ≤
      ((Finset.univ.filter (fun x : Ticket => (Event.path k x).site 44 = z)).card : ℚ) := by
  let f := fun x : Ticket => (Event.path k x).site 44
  have other := groupCount f (univ.filter (fun x => ¬ f x = z)) (univ.erase z)
    (fun x hx => mem_erase.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩)
    (siteBudget k 44) 1 (fun T _ h => by rw [mul_one]; exact terminal_max k T h)
  rw [mul_one,card_erase_of_mem (mem_univ _),card_univ,show Fintype.card Site=2049 from Fintype.card_fin _,
    show 2049-1=2048 by decide] at other
  have tot := card_filter_add_card_filter_not (s:=univ) (fun x => f x = z)
  rw [card_univ] at tot
  have sum : (↑(univ.filter fun x => f x = z).card : ℚ) +
      (↑(univ.filter fun x => ¬ f x = z).card : ℚ) = Fintype.card Ticket := by
    exact_mod_cast tot
  have gap : (Fintype.card Ticket : ℚ) / (2049 + 1/4096) + (↑(2048:ℕ):ℚ)*siteBudget k 44 ≤
      Fintype.card Ticket := by
    rw [free_count k,siteBudget]
    have nf : 0 ≤ free k := sparseNonneg _ (free_sparse k)
    fin_cases k <;> norm_num [Event.width,ceiling] at nf ⊢ <;> linarith only [nf]
  change _ ≤ (↑(univ.filter fun x => f x = z).card : ℚ)
  exact le_of_add_le_add_right ((add_le_add_right other _).trans (gap.trans_eq sum.symm))

private theorem indicatorMean {X : Type} [Fintype X] (P : X → Prop) [DecidablePred P] :
    (avg fun x => Masks.ind (P x)) =
      ((univ.filter P).card : ℚ) / Fintype.card X := by
  have eq (x : X) : Masks.ind (P x) = if P x then (1:ℚ) else 0 := by
    by_cases h : P x <;> simp [Masks.ind,h]
  unfold avg
  simp only [eq]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem conditionalCount {X : Type} [Fintype X] [Nonempty X] (P R : X → Prop)
    [DecidablePred R] (M : ℚ) (nn : 0 ≤ M)
    (upper : ∀ S : Finset X, (∀ x ∈ S, P x ∧ R x) → (S.card:ℚ) ≤ M/2048)
    (lower : (Fintype.card X:ℚ)/(2049 + 1/4096) ≤ ((univ.filter R).card:ℚ)) :
    (avg fun x => Masks.ind (P x ∧ R x)) ≤ (M/Fintype.card X * ((2049 + 1/4096)/2048)) *
      (avg fun x => Masks.ind (R x)) := by
  have hv : (0:ℚ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  rw [indicatorMean,indicatorMean,←mul_div_assoc,div_le_div_iff_of_pos_right hv]
  have g := mul_le_mul_of_nonneg_left lower
    (show 0 ≤ M / Fintype.card X * ((2049 + 1/4096)/2048) by positivity)
  refine (upper _ (fun _ hx => (mem_filter.mp hx).2)).trans (le_trans (le_of_eq ?_) g)
  field_simp

theorem sparsePoint (k : Fin 3) {t d : ℕ} (ht : t ≤ 33+d) (hd : d ≤ 4) (Q : Site → Prop)
    (single : ∀ x y,Q x → Q y → x=y) (z : Terminal) :
    (avg fun x => if tag k x=z then Masks.ind (Q ((Event.path k x).site t)) else 0) ≤
      (marginal k t * 2^d * ((2049 + 1/4096)/2048)) * (avg fun x => if tag k x=z then (1:ℚ) else 0) := by
  have r := siteMass k (fun c => Q ((routeOf k c).site t)) z
  simp only [drawSite k _ t (by omega)] at r
  have s := siteMass k (fun _ => True) z
  simp only [show Masks.ind True = 1 by simp [Masks.ind],true_and] at s
  rw [r,s,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (colRate_nonneg k _)
  rw [←marginal_eq,div_mul_eq_mul_div]
  have nn := sparseNonneg _ (ticket_site k (by omega : t≤44) ∅ (by simp))
  refine conditionalCount (fun x : Ticket => Q ((Event.path k x).site t))
    (fun x => (Event.path k x).site 44 = z.1) _ (mul_nonneg nn (pow_nonneg (by norm_num) _)) ?_ (terminal_lower k z.1)
  intro S h
  exact terminal_upper k ht hd S (fun x hx y hy => single _ _ (h x hx).1 (h y hy).1)
    z.1 (fun x hx => (h x hx).2)

private theorem evalTag (k : Fin 3) (f : Unit → Ticket → ℚ) (z : Terminal) :
    massAt f (tag k) () z = avg (fun x => if tag k x=z then f () x else 0) := by
  unfold massAt
  congr 1
  funext x
  by_cases h : tag k x=z <;> simp only [h,if_true,if_false]

theorem terminal (k : Fin 3) {t : ℕ} (ht : t ≤ 27) (r : Ticket) :
    OneRate k t r (tag k) (2^(t-23)/2047) := by
  intro e h z
  rw [evalTag,evalTag]
  have lo := ((mem_tokens _).mp h).1
  have hi : t+1+e.1 ≤ 33+(t-23) := by omega
  let Q (x : Site) := t+1+e.1 ≤ 45 ∧ 6 ≤ k.val+t+e.1 ∧
    (firstFrame k r t).atSite e.1 x (1024+e.2)
  have pos : 0 ≤ avg (fun x => if tag k x = z then (1:ℚ) else 0) := by
    unfold avg
    exact div_nonneg (sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl) (Nat.cast_nonneg _)
  by_cases age : 6 ≤ k.val+t+e.1
  · have eq (x : Ticket) : At k t r e x = Q ((Event.path k x).site (t+1+e.1)) := rfl
    simp only [eq]
    refine le_trans (sparsePoint k hi (by omega) Q (fun _ _ a b => FrameOf.siteUnique a.2.2 b.2.2) z) ?_
    apply mul_le_mul_of_nonneg_right _ pos
    have bound : marginal k (t+1+e.1) ≤ (1:ℚ)/2048 :=
      flat k ⟨t+1+e.1,by omega⟩ (by dsimp;omega)
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound
      (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) (t-23))) (by norm_num)) (by
      have a : (0:ℚ) ≤ 2^(t-23) := by positivity
      linarith only [a])
  have no (x : Ticket) : ¬ At k t r e x := fun a => age a.2.1
  simp only [Masks.ind,no,if_false,ite_self,avgConst]
  exact mul_nonneg (by positivity) pos

#print axioms terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
