import Uniform2754HighSourceContacts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset Contacts Batch PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

section
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000
variable (k : Fin 3) {R : Type} [Fintype R]

theorem prefixCount {a : ℕ} (ha : a+11 ≤ 44) (s : Site) (P : Core k × R → Prop)
    (stable : ∀ x b, P x → P (patch k a x.1 b,x.2)) :
    (univ.filter (fun x => P x ∧ (routeOf k x.1).site (a+11)=s)).card * 2048 ≤
    (univ.filter P).card := by
  rw [show 2048 = Fintype.card (Bits 11) from (bitCount 11).symm,←card_univ,←card_product]
  apply card_le_card_of_injOn (fun z => (patch k a z.1.1 z.2,z.1.2))
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,stable _ _ (mem_filter.mp (mem_product.mp hz).1).2.1⟩
  intro x hx y hy eq
  have he := congrArg Prod.fst eq
  change patch k a x.1.1 x.2 = patch k a y.1.1 y.2 at he
  have same : (routeOf k x.1.1).site a = (routeOf k y.1.1).site a := by
    rw [←patchStart k a x.1.1 x.2 a le_rfl,←patchStart k a y.1.1 y.2 a le_rfl,he]
  have finalEq : (routeOf k x.1.1).site (a+11) = (routeOf k y.1.1).site (a+11) :=
    ((mem_filter.mp (mem_product.mp hx).1).2.2).trans ((mem_filter.mp (mem_product.mp hy).1).2.2).symm
  have sameBits := intervalBits same finalEq
  refine Prod.ext ?_ ?_
  · have e2 := congrArg Prod.snd eq
    refine Prod.ext ?_ e2
    refine Prod.ext ?_ ?_
    · have e := congrArg Prod.fst he
      exact e
    funext i
    by_cases h : a ≤ i.val ∧ i.val<a+11
    · have e := bitsAt sameBits h.1 h.2
      simpa only [routeOf,dif_pos i.isLt] using e
    have e := congrFun (congrArg Prod.snd he) i
    simpa only [patch,dif_neg h] using e
  rw [←patchBits k ha x.1.1 x.2,←patchBits k ha y.1.1 y.2,he]


def rewriteBits (a : ℕ) (x : Ticket) (b : Bits 11) :=
  (draw k).symm (patch k a (draw k x).1 b,(draw k x).2)

theorem prefixPoint {a : ℕ} (ha : a+11 ≤ 44) (s : Site) (P : Ticket → Prop)
    (stable : ∀ x b, P x → P (rewriteBits k a x b)) :
    avg (fun x => Masks.ind (P x ∧ (Event.path k x).site (a+11)=s)) ≤
      avg (fun x => Masks.ind (P x)) / 2048 := by
  let Q := fun z => P ((draw k).symm z)
  have h := prefixCount k ha s Q (by
    intro x b p
    have t := stable ((draw k).symm x) b p
    simpa only [rewriteBits,Equiv.apply_symm_apply,Q] using t)
  rw [avgCongr (draw k),avgCongr (draw k) (fun x => Masks.ind (P x))]
  simp only [← drawSite k _ _ ha,Equiv.apply_symm_apply,avg,Masks.ind,←sum_filter,
    sum_const,nsmul_eq_mul,mul_one]
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<2048),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h
end

variable {n : ℕ}
def probability {A : Type} [Fintype A] (P : A → Prop) := avg (fun x => Masks.ind (P x))

theorem probNN {A : Type} [Fintype A] (P : A → Prop) : 0 ≤ probability P := by
  unfold probability avg
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro x _
  unfold Masks.ind
  split <;> norm_num

theorem probMono {A : Type} [Fintype A] {P Q : A → Prop} (h : ∀ x, P x → Q x) :
    probability P ≤ probability Q := by
  apply avgMono
  intro x
  unfold Masks.ind
  split_ifs <;> first | norm_num | exact h x ‹_›
  exact h x ‹_› |> ‹¬Q x›

def history (H : Fin n → Ticket → Prop) (a : Bucket n) := ∀ i, H i (a i)

theorem historyProb (H : Fin n → Ticket → Prop) :
    probability (history H) = ∏ i, probability (H i) := by
  have h (a : Bucket n) : univ ⊆ liveSet univ H a ↔ history H a := by
    simp [history,liveSet,subset_iff]
  simpa only [probability,h] using prescribed univ univ (Subset.refl _) H

theorem historyHit (s t : Finset (Fin n)) (ht : t ⊆ s)
    (H P : Fin n → Ticket → Prop) (r : Fin n → ℚ)
    (hit : ∀ i ∈ s, probability (fun x => H i x ∧ P i x) ≤ probability (H i) * r i) :
    probability (fun a => history H a ∧ t ⊆ liveSet s P a) ≤
      probability (history H) * ∏ i ∈ t, r i := by
  let Q := fun i x => H i x ∧ (i ∈ t → P i x)
  have eq : (fun a => history H a ∧ t ⊆ liveSet s P a) = history Q := by
    funext a
    apply propext
    constructor
    · exact fun z i => ⟨z.1 i, fun m => (mem_filter.mp (z.2 m)).2⟩
    exact fun z => ⟨fun i => (z i).1, fun i m => mem_filter.mpr ⟨ht m,(z i).2 m⟩⟩
  rw [eq,historyProb,historyProb,←prod_sdiff (subset_univ t),←prod_sdiff (subset_univ t)
    (f:=fun i => probability (H i)),mul_assoc,←prod_mul_distrib]
  have out : ∏ i ∈ univ \ t, probability (Q i) = ∏ i ∈ univ \ t, probability (H i) := by
    apply prod_congr rfl
    intro i hi
    simp [Q,(mem_sdiff.mp hi).2]
  rw [out]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => probNN _)
  apply prod_le_prod (fun i _ => probNN _)
  intro i hi
  simpa only [Q,hi,true_implies] using hit i (ht hi)

theorem historyTail (s : Finset (Fin n)) (H P : Fin n → Ticket → Prop) (r : Fin n → ℚ)
    (hr : ∀ i, 0≤r i) (d late : ℕ) (E : ℚ) (mass : ∑ i ∈ s, r i ≤ 16*(2*E+late/2048))
    (hit : ∀ i ∈ s, probability (fun x => H i x ∧ P i x) ≤ probability (H i) * r i) :
    probability (fun a => history H a ∧ d≤(liveSet s P a).card) ≤
      probability (history H) * min 1 ((16*(2*E+late/2048))^d / d.factorial) := by
  rw [mul_min_of_nonneg _ _ (probNN _),mul_one]
  apply le_min (probMono (fun _ h => h.1))
  have bound : subsetCost s r d ≤ (16*(2*E+late/2048))^d / d.factorial :=
    (subsetFactorial s r hr d).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg fun i _ => hr i) mass d) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (probNN _))
  rw [subsetCost,mul_sum]
  refine le_trans ?_ (sum_le_sum (fun t ht => historyHit s t (mem_powersetCard.mp ht).1 H P r hit))
  unfold probability avg
  rw [←sum_div,sum_comm (s:=s.powersetCard d)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro a _
  have nn (t : Finset (Fin n)) (_ : t ∈ s.powersetCard d) :
      0 ≤ Masks.ind (history H a ∧ t ⊆ liveSet s P a) := by
    unfold Masks.ind
    split <;> norm_num
  by_cases h : history H a ∧ d≤(liveSet s P a).card
  · obtain ⟨t,ht,card⟩ := exists_subset_card_eq h.2
    have hm := mem_powersetCard.mpr (And.intro (Subset.trans ht (filter_subset _ s)) card)
    simpa only [Masks.ind,if_pos h,if_pos (And.intro h.1 ht)] using (single_le_sum nn hm)
  rw [show Masks.ind (history H a ∧ d≤(liveSet s P a).card)=0 from if_neg h]
  exact sum_nonneg nn
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
