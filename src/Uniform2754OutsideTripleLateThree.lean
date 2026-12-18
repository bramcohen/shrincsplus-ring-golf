import Uniform2754OutsideTripleLateSlot
import Uniform2754OutsideTriplePrefixSlot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Late
open Finset Contacts Batch Function Tensor Paths Repair
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
variable {n : ℕ} {k : Fin 3} {r : Ticket} {x y : Ticket} {s u m : ℕ}

def finish (k : Fin 3) (r : Ticket) (a : Bucket n) := serves k r (tag k ∘ a)
def reachesLate : Occurrence := fun k n a r => ∃ j : Fin 44, 32 ≤ j.val ∧ deepAt j.val k n a r

theorem keepEnd (h : Prefix.fixed k m x y) (hm : m ≤ 44) (a : Bucket n) (i : Fin n) :
    finish k r (update a i x) = finish k r (update a i y) := by
  have u : tag k x = tag k y :=
    Prod.ext (Prefix.later h 44 hm le_rfl) (congrArg (fun z => z.2.1) h.2.1)
  have eq : tag k ∘ update a i x = tag k ∘ update a i y := by
    funext b
    by_cases e : b=i
    · subst b; simp [u]
    simp [update_of_ne e]
  unfold finish
  rw [eq]

theorem keepHit (h : Prefix.fixed k m x y) (hm : m ≤ u+11) (hu : u+11 ≤ 44)
    (a : Bucket n) (i : Fin n) :
    hit u k r (update a i x) = hit u k r (update a i y) := by
  have e (b : Fin n) : (Event.path k (update a i x b)).site (u+11) =
      (Event.path k (update a i y b)).site (u+11) := by
    by_cases g : b=i
    · subst b; simp only [update_self,Prefix.later h (u+11) hm hu]
    simp [update_of_ne g]
  simp only [hit,e]

theorem suffix (h : Window.same k s x y) : Prefix.fixed k (s+22) x y :=
  ⟨h.1.1,h.1.2.1,fun i hi => h.1.2.2 i (Or.inr hi),h.2⟩

set_option linter.constructorNameAsVariable false in
theorem first (r : Ticket) (W : Bucket n → ℚ) (nn : ∀ a,0 ≤ W a)
    (cover : ∀ a, reachesLate k n a r → W a=1)
    (stable : ∀ a i x y, Prefix.fixed k 21 x y → W (update a i x) = W (update a i y)) :
    (avg fun a => Masks.ind (reachesLate k n a r)) ≤ (4*n/1023) * avg W := by
  let B (z : Fin n × Bool × Bool) (a : Bucket n) :=
    Repair.slotSite k r z.2.1 z.2.2 ((Event.path k (a z.1)).site 11)
  have h := unionCost (fun a => reachesLate k n a r) (fun _ => False) B W nn (by
    intro a p
    have one := cover a p
    obtain ⟨j,hj,d⟩ := p
    obtain ⟨i,c,b,u⟩ := Repair.slotCover (by omega : 10 < j.val) d
    exact ⟨one,Or.inr ⟨(i,c,b),u⟩⟩)
  simp only [if_false,sum_const_zero,zero_add] at h
  have single (z : Fin n × Bool × Bool) :
      (∑ a, if B z a then W a else 0) ≤ 1/1023 * ∑ a,W a :=
    Prefix.single (k:=k) (r:=r) z.1 z.2.1 z.2.2 (m:=21) (by decide) (by decide) nn
      (fun a => stable a z.1)
  unfold avg
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine h.trans ((sum_le_sum fun z _ => single z).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

def factor (n : ℕ) : ℚ := 4*n/1023 * (4*n/2047)^2

theorem three (k : Fin 3) (n : ℕ) (r : Ticket) :
    (avg fun a => Masks.ind (reachesLate k n a r)) ≤
      factor n * avg (fun a => Masks.ind (guardEvent k n a r)) := by
  let A (a : Bucket n) := hit 10 k r a ∧ hit 21 k r a ∧ finish k r a
  let B (a : Bucket n) := hit 21 k r a ∧ finish k r a
  let C (a : Bucket n) := finish k r a
  have h := first (k:=k) r (fun a => Masks.ind (A a)) (fun _ => indNN _)
    (by
      rintro a ⟨j,hj,d⟩
      apply if_pos
      exact ⟨slotCover (s:=10) (by omega : 10+10 < j.val) d,
        slotCover (s:=21) (by omega : 21+10 < j.val) d,(serves_iff _ _ _).mpr d.1.2⟩)
    (by
      intro a i x y u
      simp only [A,keepHit (r:=r) (u:=10) u (by decide) (by decide) a i,
        keepHit (r:=r) (u:=21) u (by decide) (by decide) a i,keepEnd (r:=r) u (by decide) a i])
  have g := slotMean (k:=k) (r:=r) (W:=fun a => Masks.ind (B a)) (s:=10) (by decide)
    A (fun _ => indNN _) (fun _ d => ⟨if_pos d.2,d.1⟩)
    (by
      intro a i x y u
      simp only [B,keepHit (r:=r) (u:=21) (suffix u) (by decide) (by decide) a i,
        keepEnd (r:=r) (suffix u) (by decide) a i])
  have e := slotMean (k:=k) (r:=r) (W:=fun a => Masks.ind (C a)) (s:=21) (by decide)
    B (fun _ => indNN _) (fun _ d => ⟨if_pos d.2,d.1⟩)
    (by
      intro a i x y u
      simp only [C,keepEnd (r:=r) (suffix u) (by decide) a i])
  have eq : C = fun a => guardEvent k n a r := by
    funext a
    exact propext (serves_iff _ _ _)
  rw [eq] at e
  unfold factor
  rw [pow_two,mul_assoc,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (g.trans (mul_le_mul_of_nonneg_left e
    (by positivity))) (by positivity))

#print axioms three
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Late
