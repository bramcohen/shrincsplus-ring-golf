import RootFitsPay
namespace Short2755.Primary.RootGame.FitsCert
open Windows RateAudit Finset Distinct
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000

abbrev Tail := Fin 512 × Fin 412
abbrev Branch := Fin 992 × Tail
abbrev P := Fin 512 × Branch
def kind (b : Fin 992) (d : Fin 412) : Fin 3 :=
  if b.val < 960 then (if d.val < 312 then 0 else 1)
  else (if d.val < 312 then 1 else 2)
def cls (p : P) := kind p.2.1 p.2.2.2
def hit (t u : Fin 3) : ℕ := if u = t then 1 else 0
def copies (t : Fin 3) : ℕ := slot t
def bill (g : Fin 3 → ℕ) (s : Finset P) := ∑ p ∈ s, g (cls p)

theorem splitB (x y : ℕ) :
    (∑ b : Fin 992, if b.val < 960 then x else y) = 960*x + 32*y := by
  have e (b : Fin 992) : (if b.val < 960 then x else y) =
      (if b.val < 960 then x else 0) + (if ¬b.val < 960 then y else 0) := by
    split <;> simp_all
  simp_rw [e]
  rw [sum_add_distrib,←sum_filter,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  congr 2

theorem splitD (x y : ℕ) :
    (∑ d : Fin 412, if d.val < 312 then x else y) = 312*x + 100*y := by
  have e (d : Fin 412) : (if d.val < 312 then x else y) =
      (if d.val < 312 then x else 0) + (if ¬d.val < 312 then y else 0) := by
    split <;> simp_all
  simp_rw [e]
  rw [sum_add_distrib,←sum_filter,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  congr 2

theorem allBill (g : Fin 3 → ℕ) :
    bill g univ = 512*(960*(512*(312*g 0+100*g 1))+32*(512*(312*g 1+100*g 2))) := by
  have e (b : Fin 992) : (∑ d : Fin 412, g (kind b d)) =
      if b.val < 960 then 312*g 0+100*g 1 else 312*g 1+100*g 2 := by
    by_cases h : b.val < 960
    · simp only [kind,h,if_true,apply_ite g,splitD]
    · simp only [kind,h,if_false,apply_ite g,splitD]
  unfold bill cls
  simp only [Fintype.sum_prod_type,e,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    mul_ite,splitB]

theorem full (t : Fin 3) : bill (hit t) univ = npos t := by
  rw [allBill]
  fin_cases t <;> decide +kernel
theorem massFull : bill copies univ = Z := by rw [allBill]; decide +kernel
theorem countEq (s : Finset P) (t : Fin 3) : Distinct.count cls s t = bill (hit t) s := by
  simp [Distinct.count,bill,hit]

structure Bad where
  leaf : Finset P
  branch : Finset Branch
  tail : Finset Tail
  h0 : leaf.card ≤ 614407
  h1 : branch.card ≤ 82
  h2 : tail.card ≤ 2

def firstCut (a : Bad) : Finset P := univ ×ˢ a.branch
def secondCut (a : Bad) : Finset P := univ ×ˢ (univ ×ˢ a.tail)
def live (a : Bad) : Finset P := univ \ (a.leaf ∪ firstCut a ∪ secondCut a)

theorem union (g : Fin 3 → ℕ) (s t : Finset P) :
    bill g (s ∪ t) ≤ bill g s + bill g t := by
  unfold bill
  exact (Nat.le_add_right _ _).trans_eq sum_union_inter

theorem lossBound (a : Bad) (g : Fin 3 → ℕ) (x y : ℕ) (hx : ∀ t, g t ≤ x)
    (hy : ∀ d, (∑ b : Fin 992, g (kind b d)) ≤ y) :
    bill g univ ≤ bill g (live a) + (614407*x + 512*82*x + 512*y*2) := by
  have z (s : Finset P) : bill g s ≤ s.card*x := by
    exact (sum_le_card_nsmul _ _ _ fun p _ => hx (cls p)).trans_eq (by rw [smul_eq_mul])
  have u := (z a.leaf).trans (Nat.mul_le_mul_right x a.h0)
  have v : bill g (firstCut a) ≤ 512*82*x := by
    refine (z _).trans (Nat.mul_le_mul_right x ?_)
    simpa [firstCut] using Nat.mul_le_mul_left 512 a.h1
  have w : bill g (secondCut a) ≤ 512*y*2 := by
    unfold bill secondCut cls
    rw [sum_product]
    simp only [sum_product,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    rw [sum_comm]
    have bound := sum_le_card_nsmul a.tail (fun t => ∑ b : Fin 992, g (kind b t.2)) y
      (fun t _ => hy t.2)
    rw [smul_eq_mul] at bound
    exact (Nat.mul_le_mul_left 512 (bound.trans (Nat.mul_le_mul_right y a.h2))).trans_eq (by ring)
  have both := (union g (a.leaf ∪ firstCut a) (secondCut a)).trans
    (Nat.add_le_add ((union g a.leaf (firstCut a)).trans (Nat.add_le_add u v)) w)
  apply le_trans _ (Nat.add_le_add_left both _)
  exact (sum_sdiff (f:=fun p => g (cls p)) (subset_univ _)).symm.le

theorem fan (g : Fin 3 → ℕ) (d : Fin 412) :
    (∑ b : Fin 992, g (kind b d)) =
    if d.val < 312 then 960*g 0+32*g 1 else 960*g 1+32*g 2 := by
  by_cases h : d.val < 312
  · simp only [kind,h,if_true,apply_ite g,splitB]
  · simp only [kind,h,if_false,apply_ite g,splitB]

theorem liveCounts (a : Bad) (t : Fin 3) :
    npos t ≤ Distinct.count cls (live a) t + missing t ∧
    Distinct.count cls (live a) t ≤ npos t := by
  rw [countEq,←full t]
  constructor
  · have h := lossBound a (hit t) 1 (if t = 2 then N 1 - deep 1 else N 1)
      (fun u => by simp [hit]; split <;> decide)
      (fun d => by rw [fan]; split <;> fin_cases t <;> decide +kernel)
    simpa only [missing,mul_one] using h
  · exact sum_le_sum_of_subset (subset_univ _)

def weight (a : Bad) := bill copies (live a)
theorem liveMass (a : Bad) : Zm ≤ weight a ∧ weight a ≤ Z := by
  constructor
  · have h := lossBound a copies 36 (Z1*6)
      (fun t => by fin_cases t <;> decide +kernel)
      (fun d => by rw [fan]; split <;> decide +kernel)
    rw [massFull] at h
    have e : Z = Zm + (614407*36+512*82*36+512*(Z1*6)*2) := by decide +kernel
    unfold weight
    omega
  · rw [←massFull]
    exact sum_le_sum_of_subset (subset_univ _)

def draw (a : Bad) : Law P where
  wt p := if p ∈ live a then rate (weight a) (cls p) else 0
  pos p := by unfold rate; split <;> positivity
  unit := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    unfold rate
    rw [←sum_div,←Nat.cast_sum]
    change (weight a:ℚ) / weight a = 1
    have e : 0 < weight a := lt_of_lt_of_le (by decide +kernel : 0 < Zm) (liveMass a).1
    exact div_self (by positivity)

def layout {K : Type} [Fintype K] (ν : Law K) (a : K → Bad) : Layout P K where
  ν := ν
  cls := cls
  sets k := live (a k)
  mass k := weight (a k)
  draws k := draw (a k)
  live _ _ h := if_pos h
  weights k := by
    obtain ⟨h,i⟩ := liveMass (a k)
    exact ⟨by exact_mod_cast h,by exact_mod_cast i⟩
  counts k := liveCounts (a k)
#print axioms layout
end
end Short2755.Primary.RootGame.FitsCert
