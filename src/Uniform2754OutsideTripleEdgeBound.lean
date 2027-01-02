import Uniform2754OutsideTripleEdgeTable
import Uniform2754OutsideTripleRepairIID
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
section
open Finset Repair Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
theorem checkAll (b : ℕ) (hb : b < 1024) : checkRow b := by
  have aux (i : Fin 32) : checkRow (32*(b/32)+i.val) := by
    have l : b/32 ≤ 31 := by omega
    interval_cases b/32
    · exact chunk0 i
    · exact chunk1 i
    · exact chunk2 i
    · exact chunk3 i
    · exact chunk4 i
    · exact chunk5 i
    · exact chunk6 i
    · exact chunk7 i
    · exact chunk8 i
    · exact chunk9 i
    · exact chunk10 i
    · exact chunk11 i
    · exact chunk12 i
    · exact chunk13 i
    · exact chunk14 i
    · exact chunk15 i
    · exact chunk16 i
    · exact chunk17 i
    · exact chunk18 i
    · exact chunk19 i
    · exact chunk20 i
    · exact chunk21 i
    · exact chunk22 i
    · exact chunk23 i
    · exact chunk24 i
    · exact chunk25 i
    · exact chunk26 i
    · exact chunk27 i
    · exact chunk28 i
    · exact chunk29 i
    · exact chunk30 i
    · exact chunk31 i
  have z := aux ⟨b%32,by omega⟩
  simp only at z
  rwa [Nat.div_add_mod] at z

theorem entered (b : ℕ) (e : Token) (he : e ∈ tokens) (age : 4 ≤ e.1)
    (gt : b < nextPos e) (gap : skip b e ≤ 31) : e ∈ menu b := by
  obtain ⟨hi,c⟩ := (mem_tokens _).mp he
  rcases e with ⟨i,x⟩
  dsimp only at age hi c
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range'.mpr ⟨i-4,by omega,by omega⟩,List.mem_map.mpr ⟨x,List.mem_range'.mpr ⟨x-idx b i,?_,?_⟩,rfl⟩⟩
  all_goals unfold idx
  all_goals interval_cases i <;> norm_num [nextPos,reach,skip,lower,Geometry.size] at gt gap ⊢ <;> omega

def ratio : ℚ := 13/12
def price (d : ℕ) : ℚ := (coeff d:ℚ)/13^36
def rate : ℚ := 1/2048*(2050/2048)
theorem pay (b : ℕ) (hb : b < 1024) :
    base * price (1024-b) + (∑ e ∈ (menu b).toFinset, price (skip b e)*value (nextPos e)) *
      (10*rate) ≤ value b := by
  have h := checkAll b hb
  unfold checkRow at h
  have r := (Nat.add_le_add_left (Nat.mul_le_mul_left 20500
    (sumList (menu b) (due b))) (base * coeff (1024-b) * 2048^2)).trans h
  have w : (base:ℚ) * coeff (1024-b) * 2048^2 +
      20500 * ∑ e ∈ (menu b).toFinset, (coeff (skip b e):ℚ) * value (nextPos e)
      ≤ 13^36 * 2048^2 * value b := by
    unfold due at r
    exact_mod_cast r
  unfold price rate
  simp_rw [div_mul_eq_mul_div,←sum_div]
  linarith only [w]

theorem compensate (d g : ℕ) (h : d ≤ 31) (l : d ≤ g) :
    ratio^g * price d = ratio^(g-d) := by
  unfold ratio price coeff
  rw [if_pos h,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
    show g=g-d+d by omega,pow_add,Nat.add_sub_cancel,div_pow (13:ℚ) 12 d,
    show (13:ℚ)^36 = 13^(36-d)*13^d by rw [←pow_add,Nat.sub_add_cancel (show d ≤ 36 by omega)]]
  field_simp

#print axioms pay
end

open Finset Repair Contacts Batch Tensor
open _root_.Alias29.Digest (Ticket)
open scoped Classical
def deplete : ℕ → ℚ
  | 0 => 1
  | i+1 => max 1 ((i+1:ℚ)/10 * deplete i)

theorem depOne (i : ℕ) : 1 ≤ deplete i := by cases i <;> simp [deplete]
theorem depStep (i : ℕ) : (i:ℚ)*deplete (i-1) ≤ 10 * deplete i := by
  cases i with
  | zero => norm_num [deplete]
  | succ i =>
    rw [Nat.succ_sub_one, Nat.cast_succ, deplete]
    linarith only [le_max_right (1:ℚ) ((i+1:ℚ)/10 * deplete i)]

variable {n : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ}

def need (k : Fin 3) (r : Ticket) (S : Finset (Fin n)) (L : Repair.History n) (b g : ℕ)
    (a : Bucket n) := realizes k 0 r L a ∧ Chain k r a S b g

private theorem gate {α : Type} (A : Finset α) (P : Prop) [Decidable P] (f : α → ℚ) :
    (if P then ∑ i ∈ A, f i else 0) = ∑ i ∈ A, if P then f i else 0 := by
  by_cases h : P <;> simp [h]

theorem expand (nn : ∀ a, 0 ≤ W a) (S : Finset (Fin n)) (L : Repair.History n) (b g : ℕ) :
    mass W (need k r S L b g) ≤
      (if 1024-b ≤ 31 ∧ 1024-b ≤ g then mass W (realizes k 0 r L) else 0) +
      ∑ e ∈ (menu b).toFinset, if skip b e ≤ 31 ∧ skip b e ≤ g ∧ b < nextPos e ∧ e ∈ tokens then
        ∑ i ∈ S, mass W (need k r (S.erase i) ((e,i)::L) (nextPos e) (g-skip b e)) else 0 := by
  unfold mass
  simp_rw [sum_comm (s:=S) (t:=univ),gate (univ : Finset (Bucket n))]
  rw [sum_comm (s:=(menu b).toFinset) (t:=univ),←sum_add_distrib]
  apply sum_le_sum
  intro a _
  split
  · rename_i hit
    cases hit.2 with
    | finish s c =>
      refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg (fun _ _ =>
        ite_nonneg (sum_nonneg (fun _ _ => ite_nonneg (nn a) le_rfl)) le_rfl)))
      rw [if_pos ⟨s,c⟩,if_pos hit.1]
    | @step _ _ _ e i he age gt short cost hi occ rest =>
      refine le_trans ?_ (le_add_of_nonneg_left (ite_nonneg (ite_nonneg (nn a) le_rfl) le_rfl))
      apply le_trans _ (single_le_sum (fun _ _ => ite_nonneg
        (sum_nonneg (fun _ _ => ite_nonneg (nn a) le_rfl)) le_rfl)
        (List.mem_toFinset.mpr (entered b e he age gt short)))
      rw [if_pos ⟨short,cost,gt,he⟩]
      apply le_trans _ (single_le_sum (fun _ _ => ite_nonneg (nn a) le_rfl) hi)
      refine le_of_eq (Eq.symm (if_pos ⟨?_,rest⟩))
      intro z hz
      rcases List.mem_cons.mp hz with rfl|u
      · exact occ
      exact hit.1 _ u
  exact add_nonneg (ite_nonneg (ite_nonneg (nn a) le_rfl) le_rfl) (sum_nonneg (fun _ _ =>
    ite_nonneg (sum_nonneg (fun _ _ => ite_nonneg (nn a) le_rfl)) le_rfl))

theorem continued (nn : ∀ a, 0 ≤ W a)
    (paid : ∀ {S L}, Available S L → mass W (realizes k 0 r L) ≤ rate^L.length * ∑ a,W a)
    (b g : ℕ) (hb : b ≤ 1024) {S : Finset (Fin n)} {L : Repair.History n} (ok : Available S L) :
    (base:ℚ) * mass W (need k r S L b g) ≤
      value b * (ratio^g * deplete S.card * rate^L.length * ∑ a,W a) := by
  suffices ∀ m : ℕ, 1024 ≤ b+m → (base:ℚ) * mass W (need k r S L b g) ≤
      value b * (ratio^g * deplete S.card * rate^L.length * ∑ a,W a) from this 1024 (by omega)
  have rp : 0 ≤ rate := by norm_num [rate]
  have one : 1 ≤ ratio := by norm_num [ratio]
  have ratioNN : 0 ≤ ratio := zero_le_one.trans one
  have ws : 0 ≤ ∑ a,W a := sum_nonneg fun _ _ => nn _
  intro m
  induction m using Nat.strong_induction_on generalizing b g S L with
  | h m ih =>
    intro mlo
    have pos : 0 ≤ deplete S.card := zero_le_one.trans (depOne _)
    have marked := paid ok
    by_cases done : b = 1024
    · subst b
      rw [show value 1024 = base by rfl]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine le_trans ?_ (marked.trans ?_)
      · unfold mass; apply sum_le_sum; intro a _
        split
        · rename_i h; rw [if_pos h.1]
        exact ite_nonneg (nn _) le_rfl
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (pow_nonneg rp _)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one) (depOne _))) ws
    apply le_trans (mul_le_mul_of_nonneg_left (expand (k:=k) (r:=r) nn S L b g) (Nat.cast_nonneg _))
    apply le_trans _ (mul_le_mul_of_nonneg_right (pay b (by omega)) (by positivity))
    rw [mul_add,add_mul]
    apply add_le_add
    · split
      · rename_i ok'
        rw [mul_assoc (base:ℚ)]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply marked.trans
        rw [←mul_assoc,←mul_assoc,←mul_assoc,mul_comm (price _) _,compensate _ _ ok'.1 ok'.2]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (pow_nonneg rp _)
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one) (depOne _))) ws
      rw [mul_zero]
      unfold price
      positivity
    rw [mul_sum,sum_mul,sum_mul]
    apply sum_le_sum
    intro e he
    split
    · rename_i ex
      obtain ⟨d,c,gt,u⟩ := ex
      rw [mul_sum]
      refine le_trans (sum_le_sum (fun i hi => ih (1024-nextPos e) (by omega)
        (nextPos e) (g-skip b e) (min_le_left _ _) (.add ok hi u) (by omega))) ?_
      have hcard (i) (hi : i ∈ S) : (S.erase i).card = S.card-1 := card_erase_of_mem hi
      simp only [List.length_cons,pow_succ]
      rw [sum_congr rfl (fun i hi => by rw [hcard i hi] : ∀ i ∈ S, (value (nextPos e):ℚ) * (ratio^(g-skip b e) * deplete (S.erase i).card * (rate^L.length*rate) * ∑ a,W a) = (value (nextPos e):ℚ) *
         (ratio^(g-skip b e) * deplete (S.card-1) * (rate^L.length*rate) * ∑ a,W a)),
         sum_const,nsmul_eq_mul,←compensate _ _ d c]
      have px : 0 ≤ price (skip b e) := by unfold price; positivity
      have w := mul_le_mul_of_nonneg_right (depStep S.card)
          (show 0 ≤ (value (nextPos e):ℚ)*ratio^g*price (skip b e)*rate^L.length*rate*(∑ a,W a)
            by positivity)
      linarith only [w]
    rw [mul_zero]
    unfold price
    positivity

#print axioms continued
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
