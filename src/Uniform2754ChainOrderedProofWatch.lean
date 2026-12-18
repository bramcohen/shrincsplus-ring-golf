import Uniform2754ChainOrderedProofFold
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Close
open Finset Contacts PhysicalRanks Reentry.Partial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 13000

variable {I X : Type} [Fintype I] [DecidableEq I]
    {f : I → X → Site × PhysicalRanks.Column} {B D : I → Finset X} {x : Site}
    {M r : I → ℚ} {live : I → Bool}

structure Input (f : I → X → Site × PhysicalRanks.Column) (B D : I → Finset X) (x : Site)
    (M r : I → ℚ) (live : I → Bool) : Prop where
  total : ∀ i,((B i).card:ℚ) ≤ M i
  keep : ∀ i z, z ∈ B i → ∀ b, Affects (decode i (f i z)) (realize x b) → z ∈ D i
  point : ∀ i y,(((D i).filter (fun z => f i z=y)).card:ℚ) ≤
    M i * r i * volume (live i) * Masks.perColumn (side x (live i)) y

def relevant (B D : I → Finset X) (s : Finset I) (i : I) :=
  if i ∈ s then D i else B i

def quote (s : Finset I) (live : I → Bool) :=
  let e := fun i : ↥s => live i.val
  merged (heads e) (edges e)

def tabs (live : I → Bool) (r : I → ℚ) :=
  ∑ s ∈ (univ : Finset (Finset I)).filter (fun s => s.card ≤ 4), (∏ i ∈ s,r i)*quote s live

theorem team (h : Input f B D x M r live) (s : Finset I) (hs : s.card≤4) :
    (∑ a ∈ Fintype.piFinset (relevant B D s),fraction x (observe s f a)) ≤
      (∏ i,M i)*((∏ i ∈ s,r i)*quote s live) := by
  let e := fun i : ↥s => live i.val
  let C := fun i => M i * (if i ∈ s then r i else 1) * (if i ∈ s then volume (live i) else 1)
  refine le_trans (priceWitness s f (relevant B D s) C x e ?_ ?_) ?_
  · intro i y
    simp only [relevant,C,if_pos i.property]
    exact h.point _ _
  · intro i hi
    simpa only [relevant,C,if_neg hi,mul_one] using h.total i
  apply le_of_eq
  unfold C
  rw [prod_mul_distrib,prod_mul_distrib,←prod_filter,←prod_filter,filter_mem_eq_inter,
    univ_inter,prod_subtype s (fun _ => Iff.rfl) (fun i => volume (live i)),mul_assoc,mul_assoc]
  exact congrArg (fun v => (∏ i,M i)*((∏ i ∈ s,r i)*v))
    (mergedJoint e (by rw [Fintype.card_coe];exact hs))

def passed (f : I → X → Site × PhysicalRanks.Column) (x : Site) (a : I → X) (b : PhysicalRanks.Column) :=
  Guard (fun i => decode i (f i (a i))) (realize x b)
def wins (f : I → X → Site × PhysicalRanks.Column) (B : I → Finset X) (x : Site) (b : PhysicalRanks.Column) :=
  (Fintype.piFinset B).filter fun a => passed f x a b

theorem splitGuard (h : Input f B D x M r live) (b : PhysicalRanks.Column) :
    ((wins f B x b).card:ℚ) ≤
    ∑ s ∈ (univ : Finset (Finset I)).filter (fun s => s.card≤4),
      (((Fintype.piFinset (relevant B D s)).filter fun a =>
         Guard (fun i : ↥s => decode i (observe s f a i)) (realize x b)).card:ℚ) := by
  rw [←Nat.cast_sum]
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card ?_) (card_biUnion_le (s:=(univ : Finset (Finset I)).filter fun s => s.card≤4)
    (t:=fun s => (Fintype.piFinset (relevant B D s)).filter fun a =>
         Guard (fun i : ↥s => decode i (observe s f a i)) (realize x b)))
  intro a ha
  obtain ⟨un,w⟩ := mem_filter.mp ha
  obtain ⟨s,small,q,ok⟩ := fourGuard w
  refine mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,small⟩,mem_filter.mpr ⟨?_,q⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  have a0 := Fintype.mem_piFinset.mp un i
  unfold relevant
  split
  next hi => exact h.keep _ _ a0 _ (ok i hi)
  exact a0

theorem guardInvoice (h : Input f B D x M r live) :
    (∑ a ∈ Fintype.piFinset B, fraction x (fun i => f i (a i))) ≤
      (∏ i,M i)*tabs live r := by
  have both := sum_le_sum (s:=univ) fun b _ => splitGuard h b
  rw [sum_comm (s:=univ)] at both
  simp only [wins,←sum_boole] at both
  rw [sum_comm] at both
  simp_rw [sum_comm (s:=univ) (t:=Fintype.piFinset _)] at both
  have norm {J : Type} [Fintype J] [DecidableEq J] (v : Sample J) :
      (∑ b, if Guard (fun i => decode i (v i)) (realize x b) then (1:ℚ) else 0) = 1020*fraction x v := by
    rw [fraction,Masks.pass,mul_sum]
    apply sum_congr rfl
    intro b _
    rw [←mul_assoc,PhysicalRanks.uniform,show (1020:ℚ)*(1/1020)=1 by norm_num,one_mul]
    rfl
  unfold passed at both
  simp_rw [norm,←mul_sum] at both
  apply le_trans (le_of_mul_le_mul_left both (by norm_num))
  rw [tabs,mul_sum]
  exact sum_le_sum fun s hs => team h s (mem_filter.mp hs).2
#print axioms guardInvoice

def countPay (a b : ℕ) : ℚ := if a+b≤4 then merged a b else 0

def guardFold (U : Finset I) (live : I → Bool) (r : I → ℚ) (a b : ℕ) :=
  ∑ S ∈ U.powerset,(∏ i ∈ S,r i) *
    countPay (a+(S.filter (fun i => live i=true)).card) (b+(S.filter (fun i => ¬live i=true)).card)

theorem sampleCount (s : Finset I) (p : I → Prop) [DecidablePred p] :
    ((univ : Finset (↥s)).filter (fun i => p i.val)).card=(s.filter p).card := by
  simp only [card_eq_sum_ones,sum_filter]
  rw [Finset.sum_subtype s (fun _ => Iff.rfl) (fun i => if p i then 1 else 0)]

theorem asFold (live : I → Bool) (r : I → ℚ) : tabs live r = guardFold univ live r 0 0 := by
  rw [tabs,sum_filter,guardFold,show (univ : Finset I).powerset=univ from by ext;simp]
  apply sum_congr rfl
  intro S _
  simp only [quote,heads,edges,sampleCount S (fun i => live i=true),sampleCount S (fun i => ¬live i=true),countPay,Nat.zero_add,
    card_filter_add_card_filter_not,mul_ite,mul_zero]

theorem guardFoldStep (V : Finset I) (live : I → Bool) (r : I → ℚ) (a b : ℕ) {i : I}
    (hi : i ∉ V) :
    guardFold (insert i V) live r a b = guardFold V live r a b +
    r i*(if live i then guardFold V live r (a+1) b else guardFold V live r a (b+1)) := by
  unfold guardFold
  have notin {T : Finset I} (h : T ∈ V.powerset) : i ∉ T := fun q => hi (mem_powerset.mp h q)
  rw [powerset_insert,sum_union,sum_image]
  · congr 1
    cases h : live i <;> simp only [Bool.false_eq_true,if_false,if_true,mul_sum] <;>
      apply sum_congr rfl <;> intro T ht <;>
      simp only [prod_insert (notin ht),filter_insert,h,Bool.false_eq_true,if_true,if_false,
        not_true_eq_false,not_false_eq_true,card_insert_of_notMem (show i ∉ T.filter (fun j => live j=true) from
          fun q => notin ht (mem_filter.mp q).1),
        card_insert_of_notMem (show i ∉ T.filter (fun j => ¬live j=true) from fun q => notin ht (mem_filter.mp q).1),
        mul_assoc] <;> ring_nf
  · intro U hu T ht same
    simpa [notin hu,notin ht] using congrArg (fun S : Finset I => S.erase i) same
  rw [disjoint_left]
  intro S hS h
  obtain ⟨U,_,rfl⟩ := mem_image.mp h
  exact notin hS (mem_insert_self _ _)
#print axioms guardFoldStep

def used (f : I → X → Site × PhysicalRanks.Column) (B : I → Finset X) (x : Site)
    (live : I → Bool) (i : I) :=
  (B i).filter fun a => allowed x (live i) (f i a).1

theorem ofAllowed (total : ∀ i,((B i).card:ℚ) ≤ M i)
    (keep : ∀ i z, z ∈ B i → ∀ b, Affects (decode i (f i z)) (realize x b) →
      allowed x (live i) (f i z).1)
    (point : ∀ i (y : Site × PhysicalRanks.Column),allowed x (live i) y.1 →
      (((B i).filter (fun z => f i z=y)).card:ℚ) ≤ M i * r i / Fintype.card PhysicalRanks.Column) :
    Input f B (used f B x live) x M r live := by
  refine ⟨total,fun i z h b hit => mem_filter.mpr ⟨h,keep i z h b hit⟩,?_⟩
  intro i y
  unfold Masks.perColumn
  rw [←mul_div_assoc,mul_assoc _ (volume _),sideWeight]
  split
  next q =>
    rw [mul_one]
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (point i y q)
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩
  next q =>
    have no : ((used f B x live i).filter fun z => f i z=y) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      rw [←(mem_filter.mp hz).2] at q
      exact q (mem_filter.mp (mem_filter.mp hz).1).2
    rw [no,card_empty,Nat.cast_zero,mul_zero,zero_div]
#print axioms ofAllowed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Close
