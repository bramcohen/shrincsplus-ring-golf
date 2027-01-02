import Uniform2754ChainActive
namespace Uniform2754.ChainActive
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
section
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {P : Finset H}

def centers (s : H → Kind) (P : Finset H) :=
  (univ.filter fun j : ↥P => s j.val = .center).card

theorem allCenters (s : H → Kind) (P : Finset H) (sub : pool s .center ⊆ P) :
    centers s P = population s .center := by
  unfold centers population
  simp only [card_filter]
  rw [←Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ P) (fun j => if s j=.center then 1 else (0:ℕ))]
  have z : (∑ j : {j // j ∉ P}, if s j.val=.center then 1 else (0:ℕ)) = 0 := by
    apply sum_eq_zero
    intro j _
    exact if_neg (fun h => j.property (sub (mem_filter.mpr ⟨mem_univ _,h⟩)))
  rw [z,add_zero]
  refine sum_congr ?_ (fun j _ => rfl)
  congr 1;exact Subsingleton.elim _ _

def runs (k : Pick u b s P) (j : ↥P) := (emit k j).run
def counts (k : Pick u b s P) := population (fun j => output (emit k j))
def destCounts (size a c : ℕ) : Kind → ℕ
  | .one => a
  | .two => c
  | .center => size-a-c
  | _ => 0

omit [Fintype H] [DecidableEq H] in
theorem conservation (k : Pick u b s P) :
    counts k .one + counts k .two + counts k .center = P.card ∧
    counts k = destCounts P.card (counts k .one) (counts k .two) := by
  have out (j) : output (emit k j) = .one ∨ output (emit k j) = .two ∨ output (emit k j) = .center := by
    unfold output;split_ifs <;> simp
  have bal : counts k .one + counts k .two + counts k .center = P.card := by
    have e : (∑ _ : ↥P, (1:ℕ)) = P.card := by simp
    rw [←e]
    simp only [counts,population,card_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases out j with e|e|e <;> simp [e]
  refine ⟨bal,?_⟩
  funext c
  cases c <;> simp only [destCounts] <;> first | rfl | omega | skip
  all_goals
    unfold counts population
    rw [card_filter]
    apply sum_eq_zero
    intro j _
    rcases out j with e|e|e <;> simp [e]

omit [Fintype H] [DecidableEq H] in
theorem pattern (k : Pick u b s P) {n m : ℕ} (hn : centers s P = n) (hm : P.card=n+m) :
    arrivals (runs k) = m ∧ (occupied (runs k) 0 ↔ 0 < n) ∧
      ((∃ j, ((runs k j).atSlot 3).live = true) ↔ 0 < counts k .center) := by
  have ax (j : ↥P) := assigned (u:=u) (b:=b) (c:=s j.val) (r:=emit k j)
    (List.get_mem ..) (k j).property
  have e (j : ↥P) : (runs k j).toll=1 ↔ ¬ s j.val=.center := (ax j).2.2.1
  have f (j : ↥P) : ((runs k j).atSlot 0).central=true ↔ s j.val=.center := (ax j).2.1
  have g (j : ↥P) : output (emit k j) = .center ↔ ((runs k j).atSlot 3).live=true := by
    rw [output,(ax j).1]
    unfold runs;split_ifs <;> simp_all
  refine ⟨?_,?_,?_⟩
  · have z := card_filter_add_card_filter_not (s:=univ) (fun j : ↥P => s j.val=.center)
    unfold centers at hn
    rw [hn,card_univ,Fintype.card_coe,hm] at z
    simp only [arrivals,e];omega
  · rw [←hn,centers,card_pos]
    simp only [ChainBins.occupied,Finset.Nonempty,mem_filter,mem_univ,true_and,f]
  · rw [counts,population,card_pos]
    simp [Finset.Nonempty,g]

#print axioms pattern
end

section
def lane (i m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if i=0 then 0 else Lanes.nextLane i j m

variable {J : Type} [Fintype J] [DecidableEq J]
def rank {b : ℕ} (r : J → Run) (z : J → Fin (Paths.radix b)) : ℕ → ℕ
  | 0 => if retained r then 0 else Frame.outcome b r z * 2048
  | j+1 => if retained r then bin (Paths.radix b) (Frame.outcome b r z) j else 0

omit [DecidableEq J] in
theorem bounded {b : ℕ} (r : J → Run) (z : J → Fin (Paths.radix b)) :
    Frame.outcome b r z ≤ Paths.radix b := by
  unfold Frame.outcome Contacts.admitted
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem rankRow {b : ℕ} (r : J → Run) (z : J → Fin (Paths.radix b))
    (i : ℕ) (V : ℕ → ℚ) :
    row b r z i V = (∑ j ∈ range 13, (rank (b:=b) r z j:ℚ)*V (lane i (arrivals r) j)) /
      ((Paths.radix b:ℚ)*2048) := by
  rw [←blockEq b r z i V (bounded (b:=b) r z),show 13=12+1 by rfl,sum_range_succ']
  by_cases h : retained r
  · simp [block,keepEq,h,rank,lane,coeff,sum_div,div_mul_eq_mul_div]
  rw [block]
  simp only [keepEq,if_neg h,sub_zero,one_mul,zero_mul,add_zero,rank,lane,Nat.cast_zero,sum_const_zero,zero_add]
  rw [←sum_mul,total b r z (bounded (b:=b) r z)]
  push_cast
  rw [mul_right_comm,div_mul_eq_mul_div,mul_div_mul_right _ _ (by norm_num)]

variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {P : Finset H}

def denom (b n m : ℕ) : ℕ :=
  2048 * Paths.radix b ^ (n+m+1) * 16^n * 32768^m

def mass (k : Pick u b s P) (sw sh : Bool) (d : Fin 4) :=
  ∏ j : ↥P, unitCost sw sh d (s j.val) (emit k j)

def columns (k : Pick u b s P) (sw sh : Bool) (d : Fin 4) (j : ℕ) :=
  ∑ z : ↥P → Fin (Paths.radix b), mass k sw sh d * rank (b:=b) (runs k) z j

theorem perRoute (k : Pick u b s P) (sw sh : Bool) (d : Fin 4) (i : ℕ) (V : ℕ → ℚ)
    {n m : ℕ} (hn : centers s P = n) (hm : P.card=n+m) :
    (∏ j : ↥P, localCost sw sh d (s j.val) (emit k j)) *
      ((∑ z, row b (runs k) z i V) / (Paths.radix b:ℚ)^P.card) =
      (∑ j ∈ range 13, (columns k sw sh d j:ℚ)*V (lane i m j)) / denom b n m := by
  rw [productCost k sw sh d hn hm,hm]
  simp_rw [rankRow (b:=b) (runs k) _ i V,(pattern k hn hm).1,←sum_div]
  rw [sum_comm]
  unfold columns denom mass
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ,←mul_sum,←sum_mul]
  simp only [mul_assoc,←mul_sum]
  ring

#print axioms perRoute
end

abbrev Matrix := ℕ → ℕ → ℕ → ℕ

def contract (size : ℕ) (M : Matrix) (V : ℕ → ℕ → ℕ → ℚ) :=
  ∑ a ∈ range (size+1), ∑ c ∈ range (size+1-a), ∑ j ∈ range 13, (M a c j:ℚ)*V a c j

def bill (b n t l : ℕ) (prior : Kind → ℕ) (G : CountTable) (i : ℕ) (M : Matrix) :=
  contract (n+(t+l)) M (fun a c j =>
    G (advance prior (destCounts (n+(t+l)) a c) t l) (lane i (t+l) j)) / denom b n (t+l)

variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {P : Finset H}

def matrix (u b : ℕ) (s : H → Kind) (P : Finset H) (sw sh : Bool) (d : Fin 4) : Matrix :=
  fun a c j => ∑ k : Pick u b s P,
    if counts k .one=a ∧ counts k .two=c then columns k sw sh d j else 0

theorem aggregate (u b : ℕ) (s : H → Kind) (P : Finset H) (sw sh : Bool) (d : Fin 4)
    (V : ℕ → ℕ → ℕ → ℚ) :
    contract P.card (matrix u b s P sw sh d) V =
      ∑ k : Pick u b s P, ∑ j ∈ range 13,
        (columns k sw sh d j:ℚ)*V (counts k .one) (counts k .two) j := by
  have move (f : ℕ → ℕ → ℕ → Pick u b s P → ℚ) :
      (∑ a ∈ range (P.card+1), ∑ c ∈ range (P.card+1-a), ∑ j ∈ range 13, ∑ k, f a c j k) =
        ∑ k, ∑ a ∈ range (P.card+1), ∑ c ∈ range (P.card+1-a), ∑ j ∈ range 13, f a c j k := by
    simp_rw [sum_comm (s:=range 13) (t:=univ),sum_comm (s:=range (P.card+1-_)) (t:=univ)]
    rw [sum_comm]
  unfold contract matrix
  simp_rw [Nat.cast_sum,sum_mul]
  rw [move]
  apply sum_congr rfl
  intro k _
  have bal := (conservation k).1
  have a : counts k .one ∈ range (P.card+1) := by rw [mem_range];omega
  have c : counts k .two ∈ range (P.card+1-counts k .one) := by rw [mem_range];omega
  rw [sum_eq_single_of_mem _ a,sum_eq_single_of_mem _ c]
  · simp
  · intro x _ h; simp [Ne.symm h]
  intro x _ h; simp [Ne.symm h]

theorem activeBill (u b : ℕ) (s : H → Kind) (P : Finset H) (t l : ℕ) (sw : Bool)
    (d : Fin 4) (G : CountTable) (i n : ℕ) (hn : centers s P = n) (hm : P.card=n+(t+l)) :
    activeRow u b s P t l sw d G i =
      bill b n t l (population s) G i (matrix u b s P sw (spikeH l) d) := by
  unfold bill activeRow
  rw [←hm,aggregate,sum_div]
  apply sum_congr rfl
  intro k _
  have e := perRoute k sw (spikeH l) d i (G (advance (population s) (counts k) t l)) hn hm
  refine e.trans ?_
  rw [(conservation k).2]
  simp [destCounts]

#print axioms activeBill
end
end Uniform2754.ChainActive
