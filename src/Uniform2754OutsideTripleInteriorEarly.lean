import Uniform2754OutsideTripleInteriorGuard
import Uniform2754OutsideTripleTwoPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Function Tensor Paths Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {k : Fin 3} {n j : ℕ}


theorem fixed18 {t : ℕ} (hj : j+20 ≤ t) (ht : t ≤ 26)
    (r : Ticket) (a : Bucket n) (i : Fin n) (x y : Ticket)
    (h : retained18 k t x = retained18 k t y) :
    marked k j r (update a i x) = marked k j r (update a i y) := by
  apply sameMarked
  · have eq : tag k ∘ update a i x = tag k ∘ update a i y := by
      funext l
      by_cases z : l=i
      · subst l; simp only [comp_apply,update_self,Later.sameTag h ht]
      simp only [comp_apply,update_of_ne z]
    unfold taken
    rw [eq]
  funext l u
  unfold centers
  by_cases z : l=i
  · subst l
    rw [update_self,update_self]
    exact Later.prior h (by omega) (by omega)
  rw [update_of_ne z,update_of_ne z]

theorem repair26 (hj : j ≤ 5) (hn : n ≤ 28) (r : Ticket) :
    mass (marked k j r) (fun a => repair 26 k n a r) ≤
      1/3700 * ∑ a : Bucket n, marked k j r a :=
  repair18 (by decide) (by decide) r markedNN hn (fixed18 (by omega) (by decide) r)

set_option linter.constructorNameAsVariable false in
theorem markedContact (hj : j ≤ 5) (r : Ticket) (i : Fin n) (b : Bool) :
    mass (marked k j r) (fun a => Later.contactAt k r b (a i)) ≤
      1/2047 * ∑ a : Bucket n, marked k j r a := by
  have nn : ∀ a : Bucket n,0 ≤ marked k j r a := markedNN
  unfold mass
  apply pivot_bound _ _ i
  intro a
  simp only [update_self]
  refine disjointCharge (Later.contactAt k r b) (Window.same k 15) (fun x => marked k j r (update a i x))
    (1/2047) (fun _ => nn _) (by norm_num) ?_ ?_
  · intro x y z px py u w
    apply Window.unique u w (by decide)
    unfold Later.contactAt at px py
    have h := Geometry.childInjective (eqChild _ _ _ _ (px.symm.trans py))
    apply Fin.ext
    unfold Geometry.same at h
    change ((Event.path k x).site 26).val = ((Event.path k y).site 26).val
    omega
  intro x _
  rw [←sum_filter]
  have e : (∑ z ∈ univ.filter (Window.same k 15 x), marked k j r (update a i z)) =
      ∑ _z ∈ univ.filter (Window.same k 15 x), marked k j r (update a i x) := by
    apply sum_congr rfl
    intro z hz
    rw [mem_filter] at hz
    exact (fixed18 (j:=j) (k:=k) (t:=25) (by omega) (by decide) r a i x z
      (keep18 (k:=k) (s:=15) (t:=25) (x:=x) (y:=z) hz.2 (by decide) (by decide) (by decide))).symm
  rw [e,sum_const,nsmul_eq_mul]
  have c : (2047:ℚ) ≤ (univ.filter (Window.same k 15 x)).card := by
    exact_mod_cast Window.count k (s:=15) (by decide) x
  exact le_trans (le_of_eq (by ring :
    marked k j r (update a i x) = 1/2047*(2047*marked k j r (update a i x))))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c (nn _)) (by norm_num))

theorem markedCover (hj : j ≤ 5) (r : Ticket) (a : Bucket n)
    (h : rest j k n a r) :
    marked k j r a = 1 ∧ (repair 26 k n a r ∨ ∃ i b,Later.contactAt k r b (a i)) := by
  have reg : regularHit k n a r := h.1.1
  constructor
  · exact paid h
  by_cases f : repair 26 k n a r
  · exact Or.inl f
  obtain ⟨i,hi⟩ := TwoCut.contact 26 (by decide) reg (fun e => f e.1)
  rcases hi with l|l
  · exact Or.inr ⟨i,false,l⟩
  exact Or.inr ⟨i,true,l⟩

theorem early (hj : j ≤ 5) (hn : n ≤ 28) (r : Ticket) :
    (avg fun a => Masks.ind (rest j k n a r)) ≤
      (1/3700 + 2*n/2047) * avg (marked k j r : Bucket n → ℚ) := by
  let W := (marked k j r : Bucket n → ℚ)
  let B := fun (z : Fin n × Bool) (a : Bucket n) => Later.contactAt k r z.2 (a z.1)
  have h := unionCost (fun a => rest j k n a r) (fun a => repair 26 k n a r) B W
    markedNN (by
      intro a hit
      obtain ⟨paid,rep|⟨i,b,yes⟩⟩ := markedCover hj r a hit
      · exact ⟨paid,Or.inl rep⟩
      exact ⟨paid,Or.inr ⟨(i,b),yes⟩⟩)
  unfold avg
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have c := sum_le_sum (s:=univ) (fun z : Fin n × Bool => fun _ =>
    markedContact (k:=k) hj r z.1 z.2)
  refine h.trans ((add_le_add (repair26 (k:=k) hj hn r) c).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

#print axioms early
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
