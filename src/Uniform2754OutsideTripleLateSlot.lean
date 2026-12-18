import Uniform2754OutsideTripleWindowBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Late
open Finset Contacts Batch Function Tensor Paths Window Repair
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000
variable {s : ℕ} {n : ℕ} {k : Fin 3} {j : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- The direct visit and the immediate test share one alternative. -/
def slotSite (s : ℕ) (k : Fin 3) (r : Ticket) (c b : Bool) (u : Site) : Prop :=
  if c then ∃ v, Alias29.step v (!b) = Sibling (Event.path k r) (s+10) ∧ u = Alias29.step v b
  else Alias29.step (Sibling (Event.path k r) (s+10)) false = Alias29.step u b

private theorem injectStep {x y : Site} {b : Bool} (e : Alias29.step x b = Alias29.step y b) : x=y := by
  have h := Geometry.childInjective (eqChild _ _ _ _ e)
  apply Fin.ext
  unfold Geometry.same at h
  omega

private theorem slotUnique {c b : Bool} {u v : Site}
    (x : slotSite s k r c b u) (y : slotSite s k r c b v) : u=v := by
  cases c
  · exact injectStep ((show _ = Alias29.step u b from x).symm.trans y)
  change ∃ p, Alias29.step p (!b) = Sibling (Event.path k r) (s+10) ∧ u = Alias29.step p b at x
  change ∃ p, Alias29.step p (!b) = Sibling (Event.path k r) (s+10) ∧ v = Alias29.step p b at y
  obtain ⟨p,h,rfl⟩ := x
  obtain ⟨q,g,rfl⟩ := y
  rw [injectStep (h.trans g.symm)]

theorem slotCover {a : Bucket n} (hj : s+10 < j) (u : deepAt j k n a r) :
    ∃ i c b, slotSite s k r c b ((Event.path k (a i)).site (s+11)) := by
  rcases u.2.2.2.2 (s+10) hj with (⟨i,h⟩|⟨i,h,_⟩)|im
  · change (Event.path k (a i)).site (s+11) = Sibling (Event.path k r) (s+10) at h
    exact ⟨i,false,false,by rw [h]; exact rfl⟩
  · refine ⟨i,true,(Event.path k (a i)).dir (s+10),(Event.path k (a i)).site (s+10),h,?_⟩
    exact Path.follows _ (s+10)
  obtain ⟨i,h|h⟩ := im false
  · exact ⟨i,false,false,h⟩
  exact ⟨i,false,true,h⟩

def hit (s : ℕ) (k : Fin 3) (r : Ticket) (a : Bucket n) :=
  ∃ i c b, slotSite s k r c b ((Event.path k (a i)).site (s+11))

set_option linter.constructorNameAsVariable false in
theorem slotMean (hs : s+22 ≤ 44) (P : Bucket n → Prop) (nn : ∀ a,0 ≤ W a)
    (cover : ∀ a,P a → W a = 1 ∧ hit s k r a)
    (stable : ∀ a (i : Fin n) x y, Window.same k s x y → W (update a i x) = W (update a i y)) :
    (avg fun a => Masks.ind (P a)) ≤ (4*n/2047) * avg W := by
  let B (z : Fin n × Bool × Bool) (a : Bucket n) :=
    slotSite s k r z.2.1 z.2.2 ((Event.path k (a z.1)).site (s+11))
  have h := unionCost P (fun _ => False) B W nn (by
    intro a p
    obtain ⟨one,d⟩ := cover a p
    obtain ⟨i,c,b,u⟩ := d
    exact ⟨one,Or.inr ⟨(i,c,b),u⟩⟩)
  simp only [if_false,sum_const_zero,zero_add] at h
  have single (z : Fin n × Bool × Bool) :
      (∑ a, if B z a then W a else 0) ≤ 1/2047 * ∑ a,W a := by
    apply pivot_bound _ _ z.1
    intro a
    simp only [B,update_self]
    refine disjointCharge _ (Window.same k s) (fun x => W (update a z.1 x))
      _ (fun x => nn _) (by norm_num) ?_ ?_
    · intro x y w tx ty hx hy
      exact Window.unique hx hy hs (slotUnique tx ty)
    intro x _
    rw [←sum_filter]
    have e : (∑ y ∈ univ.filter (Window.same k s x), W (update a z.1 y)) =
        ∑ _y ∈ univ.filter (Window.same k s x), W (update a z.1 x) := by
      apply sum_congr rfl
      intro y hy
      rw [mem_filter] at hy
      exact (stable a z.1 x y hy.2).symm
    rw [e,sum_const,nsmul_eq_mul]
    have c : (2047:ℚ) ≤ (univ.filter (Window.same k s x)).card := by
      exact_mod_cast Window.count k hs x
    linarith only [mul_le_mul_of_nonneg_right c (nn (update a z.1 x))]
  unfold avg
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine h.trans ((sum_le_sum fun z _ => single z).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

#print axioms slotMean
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Late
