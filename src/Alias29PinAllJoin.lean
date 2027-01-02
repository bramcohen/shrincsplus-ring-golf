import Alias29PinAllGroup
import Mathlib.Algebra.Polynomial.Coeff
import Alias29PinAllBridge
import Alias29PinAllMenu
import Mathlib.Algebra.MonoidAlgebra.Defs
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
section
section
section
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Polynomial
def shapeTerm (P : Prop) (n : ℕ) : Polynomial ℕ :=
  if n=0 ↔ P then monomial n (if n=0 then 1 else endCount n) else 0
theorem shapeProduct (p : Fin 8 → Prop) (n : Fin 8 → ℕ) :
    (∏ i,shapeTerm (p i) (n i)) =
    if ∀ i,n i=0 ↔ p i then monomial (∑ i,n i) (variants n) else 0 := by
  split
  next h =>
    simp only [shapeTerm, h, if_true,variants,← C_mul_X_pow_eq_monomial,prod_mul_distrib,
      ←Finset.prod_pow_eq_pow_sum,←map_prod]
  next h =>
    apply Classical.not_forall.mp at h
    obtain ⟨i,e⟩ := h
    apply prod_eq_zero (mem_univ i)
    unfold shapeTerm
    exact if_neg e
def shapePoly (n : ℕ) := ∑ k ∈ range (n+1),shapeTerm False k
theorem onePoly (n : ℕ) : (∑ k ∈ range (n+1),shapeTerm True k) = 1 := by
  rw [sum_eq_single_of_mem 0 (by simp)]
  · simp [shapeTerm,monomial_zero_left]
  intro k _ h
  simp [shapeTerm,h]
#print axioms shapeProduct
def miss8 (p : Fin 8 → Prop) := (univ.filter fun i => ¬p i).card
theorem prodShape (p : Fin 8 → Prop) (n : ℕ) :
    (shapePoly n)^miss8 p =
    ∑ a ∈ Fintype.piFinset (fun _ : Fin 8 => range (n+1)),∏ i,shapeTerm (p i) (a i) := by
  rw [← Finset.prod_univ_sum (fun _ : Fin 8 => range (n+1)) (fun i k => shapeTerm (p i) k)]
  unfold miss8
  rw [←prod_const,prod_filter]
  apply prod_congr rfl
  intro i _
  by_cases h : p i
  · simp [h,onePoly]
  simp [h,shapePoly]
def polyPrice (n d : ℕ) := ((shapePoly n)^d).coeff n * n.factorial
theorem sizeEq (R : Ranks H) (k : Bundle8 H) :
    size8 R k = polyPrice (spare k.1 k.2.1 k.2.2).card (miss8 (paid8 k.2.1 R)) := by
  unfold size8 polyPrice shapes8
  rw [prodShape,finsetSum_coeff,sum_filter]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [shapeProduct]
  split_ifs <;> simp_all [coeff_monomial,eq_comm]
#print axioms sizeEq
end

section
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Polynomial
def delta8 (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => f 0
  | n+1 => delta8 (fun i => f (i+1)-f i) n
theorem transform8 (A : Finset (Fin 8)) (f : ℕ → ℚ) :
    (∑ B ∈ A.powerset,delta8 f B.card) = f A.card := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [delta8]
  | @insert i A h ih =>
    rw [sum_powerset_insert h,card_insert_of_notMem h,ih]
    have e : (∑ B ∈ A.powerset,delta8 f (insert i B).card) =
        ∑ B ∈ A.powerset,delta8 (fun n => f (n+1)-f n) B.card := by
      apply sum_congr rfl
      intro B hb
      rw [card_insert_of_notMem (fun hi => h (mem_powerset.mp hb hi)),delta8]
    rw [e,ih]
    ring
#print axioms transform8
end

variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
def noBid8 (r : Run) (R : Ranks H) (j : H) (B : Finset (Fin 8)) :=
  ∀ i ∈ B, let t := 36+i.val
           let d := Paths.ordinary R.2 t
           ¬ d < (r.atSlot i.val).bid d (stripDigits R.1 j t)
theorem emptyBid8 (r : H → Run) (R : Ranks H) (B : Finset (Fin 8)) :
    (∏ j,Masks.ind (noBid8 (r j) R j B)) =
      Masks.ind (B ⊆ univ.filter fun i => ¬paid8 r R i) := by
  have e : (B ⊆ univ.filter fun i => ¬paid8 r R i) ↔ ∀ j,noBid8 (r j) R j B := by
    simp only [subset_iff,mem_filter,mem_univ,true_and,paid8,noBid8,not_exists]
    exact ⟨fun h j i hi => h hi j,fun h i hi j => h j i hi⟩
  rw [e]
  by_cases h : ∀ j,noBid8 (r j) R j B
  · simp [Masks.ind,h]
  rw [Masks.ind,if_neg h]
  obtain ⟨j,hj⟩ := Classical.not_forall.mp h
  apply prod_eq_zero (mem_univ j)
  simp [Masks.ind,hj]
def rate8 (n : ℕ) (B : Finset (Fin 8)) := delta8 (fun d => (polyPrice n d:ℚ)) B.card
theorem signed8 (k : Bundle8 H) (R : Ranks H) :
    (size8 R k:ℚ) = ∑ B : Finset (Fin 8),rate8 (spare k.1 k.2.1 k.2.2).card B *
      ∏ j,Masks.ind (noBid8 (k.2.1 j) R j B) := by
  simp only [sizeEq,emptyBid8]
  simp only [Masks.ind,mul_ite,mul_one,mul_zero,←sum_filter]
  rw [show (univ.filter fun B => B ⊆ univ.filter fun i => ¬paid8 k.2.1 R i) =
      (univ.filter fun i => ¬paid8 k.2.1 R i).powerset by ext; simp]
  exact (transform8 _ (fun d => (polyPrice _ d:ℚ))).symm
#print axioms signed8
end

section
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
def transpose8 (H : Type) : Ranks H ≃ Vector11 × (H → Vector11) where
  toFun r := (r.2,fun j i => r.1 i j)
  invFun x := (fun i j => x.2 j i,x.1)
  left_inv _ := rfl
  right_inv _ := rfl
def clean8 (r : Run) (x : Vector11) (B : Finset (Fin 8)) (y : Vector11) :=
  Masks.ind (∀ i ∈ B, let t := 36+i.val
                       let d := Paths.ordinary x t
                       ¬ d < (r.atSlot i.val).bid d (Paths.ordinary y t))
theorem splitAvg8 (f : H → Vector11 → ℚ) :
    avg (fun z : H → Vector11 => ∏ j,f j (z j)) = ∏ j,avg (f j) := by
  simp only [avg,prod_div_distrib,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]
  rw [Fintype.prod_sum f]
theorem priceAvg8 (r : H → Run) (B : Finset (Fin 8)) :
    avg (fun R => ∏ j,Masks.ind (noBid8 (r j) R j B)) =
      avg (fun x => ∏ j,avg (clean8 (r j) x B)) := by
  rw [avgCongr (transpose8 H),avgProd]
  apply congrArg avg
  funext x
  exact splitAvg8 (fun j => clean8 (r j) x B)
#print axioms priceAvg8
theorem sumAvg8 {A J : Type} [Fintype A] (s : Finset J) (f : A → J → ℚ) :
    avg (fun a => ∑ j ∈ s,f a j) = ∑ j ∈ s, avg (fun a => f a j) := by
  unfold avg
  rw [sum_comm,sum_div]
def factor8 (k : Bundle8 H) :=
  ∑ B : Finset (Fin 8),rate8 (spare k.1 k.2.1 k.2.2).card B *
    avg (fun x => ∏ j,avg (clean8 (k.2.1 j) x B))
theorem factorEq8 (k : Bundle8 H) :
    avg (fun R => (size8 R k:ℚ)) = factor8 k := by
  simp only [signed8]
  rw [avgSeries]
  unfold factor8
  apply sum_congr rfl
  intro B _
  rw [avgTimes,priceAvg8]
theorem quoteEq8 (g : H → Status) :
    endQuote g = ∑ k ∈ ledger8 g, factor8 k * tagPrice g k := by
  unfold endQuote quote8
  rw [sumAvg8]
  apply sum_congr rfl
  intro k _
  rw [avgRight,factorEq8]
#print axioms quoteEq8
end

section
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
abbrev Rank8 (i : Fin 11) := Fin (radix i.val)
def swap8 (i : Fin 11) : Rank8 i × Vector11 ≃ Rank8 i × Vector11 where
  toFun a := (a.2 i,Function.update a.2 i a.1)
  invFun a := (a.2 i,Function.update a.2 i a.1)
  left_inv a := by simp
  right_inv a := by simp
theorem refresh8 (i : Fin 11) (f : Vector11 → ℚ) :
    avg f = avg (fun z : Rank8 i => avg (fun x => f (Function.update x i z))) := by
  let : Nonempty (Rank8 i) := ⟨⟨0,(Paths.limits i.val).1⟩⟩
  have e := avgCongr (swap8 i) (fun x => f x.2)
  rw [avgProd,avgProd] at e
  change avg (fun _ : Rank8 i => avg f) = _ at e
  rw [avgConst] at e
  exact e
theorem reduceRank8 (f : Rank8 9 → Rank8 10 → ℚ) :
    avg (fun x : Vector11 => f (x 9) (x 10)) = avg (fun a => avg (f a)) := by
  let : Nonempty Vector11 := ⟨fun i => ⟨0,(Paths.limits i.val).1⟩⟩
  rw [refresh8 9]
  apply congrArg avg
  funext a
  rw [refresh8 10]
  simp [Function.update_of_ne (show (10 : Fin 11) ≠ 9 by decide),avgConst]
#print axioms reduceRank8
end

section
section
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
abbrev Pick8 := Bool × Run × Bool
def legal8 (g : Status) (z : Pick8) :=
  z.2.1.valid8 ∧ (z.2.1.atSlot 0).central=g.live ∧
  (z.1=true → g.live=false) ∧ (z.2.1.toll=1 → z.1=true) ∧
  (z.2.2=true → (z.2.1.atSlot 7).live=true ∨ (z.2.1=.dark ∧ z.1=true))
def choices8 (g : Status) :=
  (univ ×ˢ (runList8 ×ˢ univ)).filter (legal8 g)
def detail8 (k : Bundle8 H) (j : H) : Pick8 :=
  (decide (j ∈ k.1),k.2.1 j,decide (j ∈ k.2.2))
def fold8 (f : H → Pick8) : Bundle8 H :=
  (univ.filter fun j => (f j).1,fun j => (f j).2.1,univ.filter fun j => (f j).2.2)
@[simp] theorem detailFold (f : H → Pick8) : detail8 (fold8 f)=f := by
  funext j
  simp [detail8,fold8]
@[simp] theorem foldDetail (k : Bundle8 H) : fold8 (detail8 k)=k := by
  simp [fold8,detail8]
theorem ledgerEq (g : H → Status) (k : Bundle8 H) :
    k ∈ ledger8 g ↔ detail8 k ∈ Fintype.piFinset (fun j => choices8 (g j)) ∧ k.2.2.card ≤ 4 := by
  simp only [ledger8,mem_filter,mem_product,mem_univ,true_and,and_true,Fintype.mem_piFinset,
    choices8,allowed8,legal8,detail8,decide_eq_true_eq]
  grind
#print axioms ledgerEq
end

variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
abbrev Degree8 := ℕ × ℕ × ℕ
abbrev Series8 := AddMonoidAlgebra ℚ Degree8
def deg8 (z : Pick8) : Degree8 :=
  (if z.1=true ∧ z.2.1=.dark ∧ ¬ z.2.2=true then 1 else 0,
   if z.2.2=true ∧ (z.2.1.atSlot 7).live=true then 1 else 0,
   if z.2.2=true ∧ ¬ (z.2.1.atSlot 7).live=true then 1 else 0)
def fee8 (B : Finset (Fin 8)) (d : Degree8) :=
  if d.2.1+d.2.2 ≤ 4 then rate8 d.1 B * merged d.2.1 d.2.2 else 0
def total8 (B : Finset (Fin 8)) : Series8 →+ ℚ :=
  (Finsupp.liftAddHom (fun d : Degree8 => AddMonoidHom.mulLeft (fee8 B d))).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
theorem single8 (B : Finset (Fin 8)) (d : Degree8) (q : ℚ) :
    total8 B (AddMonoidAlgebra.single d q) = fee8 B d*q := by
  change Finsupp.liftAddHom _ (Finsupp.single d q) = _
  rw [Finsupp.liftAddHom_apply_single]
  rfl
theorem faceCard8 (s : Finset H) (P : H → Prop) [DecidablePred P] :
    (univ.filter (fun j : ↥s => P j.val)).card =
    ∑ j : H, if j ∈ s ∧ P j then 1 else 0 := by
  simp only [←sum_filter,sum_const,smul_eq_mul,mul_one]
  apply card_bij (fun j _ => j.val)
  · intro j h
    exact mem_filter.mpr ⟨mem_univ _,j.property,(mem_filter.mp h).2⟩
  · exact fun _ _ _ _ e => Subtype.ext e
  intro j h
  exact ⟨⟨j,(mem_filter.mp h).2.1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩,rfl⟩

def dummy8 (k : Bundle8 H) : Whole H := Whole.mk k.2.1 (fun _ => none) k.2.2
theorem degreeEq8 (k : Bundle8 H) :
    (∑ j,deg8 (detail8 k j)) =
      ((spare k.1 k.2.1 k.2.2).card,heads (dummy8 k).faces,edges (dummy8 k).faces) := by
  apply Prod.ext
  · simp [Prod.fst_sum,deg8,detail8,spare]
    congr 1
    ext; simp
  apply Prod.ext
  · simpa only [Prod.fst_sum,Prod.snd_sum,deg8,detail8,decide_eq_true_eq] using!
      (faceCard8 k.2.2 (fun j => ((k.2.1 j).atSlot 7).live=true)).symm
  simpa only [Prod.snd_sum,deg8,detail8,decide_eq_true_eq] using!
    (faceCard8 k.2.2 (fun j => ¬((k.2.1 j).atSlot 7).live=true)).symm
#print axioms degreeEq8
def atom8 (g : Status) (B : Finset (Fin 8)) (x : Vector11) (z : Pick8) : Series8 :=
  AddMonoidAlgebra.single (deg8 z) (bits8 z.2.1 * (if z.1 then density g else 1) *
    avg (clean8 z.2.1 x B))
def series8 (g : Status) (B : Finset (Fin 8)) (x : Vector11) :=
  ∑ z ∈ choices8 g,atom8 g B x z
theorem prodAtom8 (g : H → Status) (B : Finset (Fin 8)) (x : Vector11) (k : Bundle8 H) :
    total8 B (∏ j,atom8 (g j) B x (detail8 k j)) =
      if k.2.2.card ≤ 4 then
        rate8 (spare k.1 k.2.1 k.2.2).card B *
        (∏ j,avg (clean8 (k.2.1 j) x B)) * tagPrice g k else 0 := by
  have h : heads (dummy8 k).faces + edges (dummy8 k).faces=k.2.2.card := by
    rw [heads,edges,card_filter_add_card_filter_not,card_univ,Fintype.card_coe]
    rfl
  unfold atom8
  have F (n : ℕ) : fee8 B (n,heads (dummy8 k).faces,edges (dummy8 k).faces) =
      if k.2.2.card ≤ 4 then rate8 n B * (dummy8 k).mergedFee else 0 := by
    change (if heads (dummy8 k).faces + edges (dummy8 k).faces ≤ 4 then rate8 n B * (dummy8 k).mergedFee else 0) = _
    rw [h]
  rw [AddMonoidAlgebra.prod_single,single8,degreeEq8,F]
  simp only [ detail8,decide_eq_true_eq,prod_mul_distrib,← prod_filter,filter_mem_eq_inter,
    univ_inter,tagPrice,Whole.raw,dummy8]
  by_cases he : k.2.2.card ≤ 4 <;> simp only [he,if_true,if_false] <;> ring
#print axioms prodAtom8
def slice8 (g : H → Status) (B : Finset (Fin 8)) (x : Vector11) :=
  total8 B (∏ j,series8 (g j) B x)
theorem sliceEq8 (g : H → Status) (B : Finset (Fin 8)) (x : Vector11) :
    slice8 g B x = ∑ k ∈ ledger8 g,rate8 (spare k.1 k.2.1 k.2.2).card B *
        (∏ j,avg (clean8 (k.2.1 j) x B)) * tagPrice g k := by
  unfold slice8 series8
  rw [prod_univ_sum,map_sum]
  let A := Fintype.piFinset (fun j => choices8 (g j))
  have e : ∀ f : H → Pick8, total8 B (∏ j,atom8 (g j) B x (f j)) =
      if (fold8 f).2.2.card ≤ 4 then
        rate8 (spare (fold8 f).1 (fold8 f).2.1 (fold8 f).2.2).card B *
        (∏ j,avg (clean8 ((fold8 f).2.1 j) x B)) * tagPrice g (fold8 f) else 0 :=
    fun f => by simpa only [detailFold] using prodAtom8 g B x (fold8 f)
  simp only [e,←sum_filter]
  refine sum_bij' (fun f _ => fold8 f) (fun k _ => detail8 k) ?_ ?_
    (fun f _ => detailFold f) (fun k _ => foldDetail k) (fun _ _ => rfl)
  · intro f h
    rw [ledgerEq,detailFold]
    exact mem_filter.mp h
  intro k h
  rw [mem_filter,foldDetail]
  exact (ledgerEq _ _).mp h
theorem collapse8 (g : H → Status) :
    endQuote g = ∑ B,avg (slice8 g B) := by
  rw [quoteEq8]
  simp only [show ∀ B, slice8 g B = _ from fun B => funext (sliceEq8 g B),sumAvg8]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [factor8,sum_mul,avgRight,avgTimes]
#print axioms collapse8
def rep8 : Fin 3 → Status
  | 0 => .centered
  | 1 => .pending
  | _ => .released 8 0 1 false
def group8 : Status → Fin 3
  | .centered => 0
  | .pending => 1
  | .released a i _ _ => if 4*a+i+1+11 ≤ 36 then 1 else 2
theorem repEq8 (g : Status) (B : Finset (Fin 8)) (x : Vector11) :
    series8 (rep8 (group8 g)) B x = series8 g B x := by
  have h : (rep8 (group8 g)).live=g.live ∧ density (rep8 (group8 g))=density g := by
    cases g with
    | centered | pending => exact ⟨rfl,rfl⟩
    | released a i rad m =>
      by_cases e : 4*a+i+1+11 ≤ 36 <;> simp [group8,e,rep8,density,endUnits,Status.live]
  have l : legal8 (rep8 (group8 g)) = legal8 g := by funext z; simp only [legal8,h.1]
  simp only [series8,choices8,atom8,l,h.2]
def count8 (g : H → Status) (i : Fin 3) := (univ.filter fun j => group8 (g j)=i).card
def reduced8 (c : Fin 3 → ℕ) :=
  ∑ B : Finset (Fin 8),avg fun x =>
    total8 B (∏ i,series8 (rep8 i) B x ^ c i)
theorem threeEq8 (g : H → Status) : endQuote g = reduced8 (count8 g) := by
  rw [collapse8,reduced8]
  apply sum_congr rfl
  intro B _
  apply congrArg avg
  funext x
  unfold slice8 count8
  congr 1
  rw [←prod_fiberwise_of_maps_to (f:=fun j => series8 (g j) B x)
    (show ∀ j ∈ univ,group8 (g j) ∈ univ from fun _ _ => mem_univ _)]
  apply prod_congr rfl
  intro i _
  rw [←prod_const]
  apply prod_congr rfl
  intro j hj
  rw [←(mem_filter.mp hj).2,repEq8]
#print axioms threeEq8
end

variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
def wordTest8 (r : Run) (B : Finset (Fin 8)) (b : Fin 11) (s : ℕ)
    (x y : Rank8 b) :=
  ∀ i ∈ B, s ≤ i.val → i.val < s+4 →
    let t := 36+i.val
    let d := digitAt b.val x t
    ¬ d < (r.atSlot i.val).bid d (digitAt b.val y t)
theorem test8 (r : Run) (B : Finset (Fin 8)) (x y : Vector11) :
    clean8 r x B y = Masks.ind (wordTest8 r B 9 0 (x 9) (y 9)) *
      Masks.ind (wordTest8 r B 10 4 (x 10) (y 10)) := by
  have e : (∀ i ∈ B, ¬ Paths.ordinary x (36+i.val) <
      (r.atSlot i.val).bid (Paths.ordinary x (36+i.val)) (Paths.ordinary y (36+i.val))) ↔
      wordTest8 r B 9 0 (x 9) (y 9) ∧ wordTest8 r B 10 4 (x 10) (y 10) := by
    constructor
    · intro h
      constructor
      · intro i hi lo up
        have l : (36+i.val)/4=(9 : Fin 11).val := by change i.val < 4 at up;omega
        simpa only [ordinaryAt x _ _ l,ordinaryAt y _ _ l] using h i hi
      intro i hi lo up
      have l : (36+i.val)/4=(10 : Fin 11).val := by omega
      simpa only [ordinaryAt x _ _ l,ordinaryAt y _ _ l] using h i hi
    intro h i hi
    by_cases l : i.val < 4
    · rw [ordinaryAt x _ 9 (by omega),ordinaryAt y _ 9 (by omega)]
      exact h.1 i hi (by omega) l
    rw [ordinaryAt x _ 10 (by omega),ordinaryAt y _ 10 (by omega)]
    exact h.2 i hi (by omega) (by omega)
  unfold clean8 Masks.ind
  rw [e]
  split_ifs <;> simp_all
def rowTest8 (r : Run) (B : Finset (Fin 8)) (b : Fin 11) (s : ℕ) (x : Rank8 b) :=
  avg fun y => Masks.ind (wordTest8 r B b s x y)
theorem cleanEq8 (r : Run) (B : Finset (Fin 8)) (x : Vector11) :
    avg (clean8 r x B) = rowTest8 r B 9 0 (x 9) * rowTest8 r B 10 4 (x 10) := by
  rw [show clean8 r x B = _ from funext (test8 r B x),reduceRank8 (fun y z => Masks.ind (wordTest8 r B 9 0 (x 9) y) * Masks.ind (wordTest8 r B 10 4 (x 10) z))]
  simp only [avgTimes,avgRight,rowTest8]
#print axioms cleanEq8
def kernel8 (g : Status) (B : Finset (Fin 8)) (a : Rank8 9) (b : Rank8 10) : Series8 :=
  ∑ z ∈ choices8 g,AddMonoidAlgebra.single (deg8 z)
    (bits8 z.2.1 * (if z.1 then density g else 1) *
      (rowTest8 z.2.1 B 9 0 a * rowTest8 z.2.1 B 10 4 b))
def pairQuote8 (c : Fin 3 → ℕ) :=
  ∑ B : Finset (Fin 8),avg fun a => avg fun b =>
    total8 B (∏ i,kernel8 (rep8 i) B a b ^ c i)
theorem pairEq8 (g : H → Status) : endQuote g = pairQuote8 (count8 g) := by
  rw [threeEq8,reduced8,pairQuote8]
  apply sum_congr rfl
  intro B _
  rw [←reduceRank8 (fun a b => total8 B (∏ i,kernel8 (rep8 i) B a b ^ count8 g i))]
  simp only [series8,atom8,cleanEq8,kernel8]
#print axioms pairEq8
end

section
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
set_option maxHeartbeats 4000000
def still4 : List Run := [.initial 0,.initial 1,.initial 2,.initial 3]
def new4 : List Run := [.visit 0,.visit 1,.visit 2,.visit 3,.send 0,.send 1,.send 2,.send 3,
  .joins 0 1,.joins 0 2,.joins 0 3,.joins 1 2,.joins 1 3,.joins 2 3]
def thru4 : List Run := [.joins 0 4,.joins 1 4,.joins 2 4,.joins 3 4]
def exits4 : List (Run × Bool) :=
  still4.map (fun r => (r,false)) ++ [(.initial 4,false),(.initial 4,true)]
abbrev Leg8 := Bool × Run × Run × Bool
def legs8 (central : Bool) : List Leg8 :=
  if central then
    still4.map (fun r => (false,r,.dark,false)) ++
    exits4.map (fun u => (false,.initial 4,u))
  else [(false,.dark,.dark,false),(true,.dark,.dark,false),(true,.dark,.dark,true)] ++
    new4.map (fun r => (true,r,.dark,false)) ++
    (thru4.flatMap fun r => exits4.map fun u => (true,r,u)) ++
    new4.map (fun r => (true,.dark,r,false)) ++
    thru4.flatMap fun r => [(true,.dark,r,false),(true,.dark,r,true)]
def offset8 : Run → Run
  | .dark => .dark
  | .initial j => .initial (4+j)
  | .joins i j => .joins (4+i) (4+j)
  | .visit i => .visit (4+i)
  | .send i => .send (4+i)
def stitch8 : Run → Run → Run
  | .dark,r => offset8 r
  | .initial _,.initial j => .initial (4+j)
  | .joins i _,.initial j => .joins i (4+j)
  | r,_ => r
def combine8 (z : Leg8) : Pick8 := (z.1,stitch8 z.2.1 z.2.2.1,z.2.2.2)
def compatible8 (z : Leg8) : Prop :=
  let r := (combine8 z).2.1
  let a := z.2.1
  let b := z.2.2.1
  r.finalBit8-r.first8 = (min a.finalBit8 4-min a.first8 4)+(min b.finalBit8 4-min b.first8 4) ∧
  ∀ i : Fin 4, r.atSlot i.val=a.atSlot i.val ∧ r.atSlot (4+i.val)=b.atSlot i.val
instance (z : Leg8) : Decidable (compatible8 z) := by unfold compatible8;dsimp only;infer_instance
theorem legsOk : ∀ c : Bool, ∀ z ∈ legs8 c, compatible8 z := by decide +kernel
/-- Natural-number code of a run (tag, then two indices below 16). Only used to compare
the finitely many picks below: `List.Nodup.of_map` needs no injectivity proof, the
`Nodup` of the coded list is what is checked. -/
private def runCode : Run → ℕ
  | .dark => 0
  | .initial j => 1 + 5 * (j + 16 * 0)
  | .joins i j => 2 + 5 * (i + 16 * j)
  | .visit i => 3 + 5 * i
  | .send i => 4 + 5 * i

private def pickCode (z : Pick8) : ℕ :=
  (if z.1 then 1 else 0) + 2 * runCode z.2.1 + 2 * 1280 * (if z.2.2 then 1 else 0)

private theorem legsCodesUnique :
    ∀ c : Bool, (((legs8 c).map combine8).map pickCode).Nodup := by decide +kernel

theorem legsUnique : ∀ c : Bool, ((legs8 c).map combine8).Nodup :=
  fun c => List.Nodup.of_map pickCode (legsCodesUnique c)
#print axioms legsOk
end

section
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
set_option maxHeartbeats 16000000
set_option maxRecDepth 22000
def offered8 (c : Bool) (z : Pick8) :=
  z.2.1.valid8 ∧ (z.2.1.atSlot 0).central=c ∧
  (z.1=true → c=false) ∧ (z.2.1.toll=1 → z.1=true) ∧
  (z.2.2=true → (z.2.1.atSlot 7).live=true ∨ (z.2.1=.dark ∧ z.1=true))
def can8 (c : Bool) (z : Pick8) : Bool :=
  let v := match z.2.1 with
    | .dark => true
    | .initial j => decide (j ≤ 8)
    | .joins i j => decide (i < j ∧ j ≤ 8)
    | .visit i | .send i => decide (i < 8)
  v && decide ((z.2.1.atSlot 0).central=c ∧
    (z.1=true → c=false) ∧ (z.2.1.toll=1 → z.1=true) ∧
    (z.2.2=true → (z.2.1.atSlot 7).live=true ∨ (z.2.1=.dark ∧ z.1=true)))
theorem canIff (c : Bool) (z : Pick8) : can8 c z=true ↔ offered8 c z := by
  rcases z with ⟨u,r,s⟩
  cases r <;> simp only [can8,Bool.and_eq_true,decide_eq_true_eq,offered8,Run.valid8]
def menuCheck8 (c : Bool) := (univ ×ˢ (runList8 ×ˢ univ)).filter (fun z => can8 c z=true)
theorem menuCount8 : ∀ c : Bool,(menuCheck8 c).card=(legs8 c).length := by decide +kernel
theorem menuPass8 : ∀ c : Bool,∀ z ∈ legs8 c,can8 c (combine8 z)=true := by decide +kernel
theorem choicesEq8 (g : Status) :
    ((legs8 g.live).map combine8).toFinset = choices8 g := by
  have e : choices8 g = menuCheck8 g.live := by
    ext z
    simp only [choices8,menuCheck8,mem_filter,canIff]
    rfl
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    have h : legal8 g (combine8 l) := (canIff ..).mp (menuPass8 _ _ hl)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨listed8 h.1,mem_univ _⟩⟩,h⟩
  rw [e,menuCount8,List.toFinset_card_of_nodup (legsUnique _),List.length_map]
#print axioms choicesEq8

end

variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
theorem rowSame8 {r v : Run} {s : ℕ} (h : ∀ i : Fin 4,r.atSlot (s+i.val)=v.atSlot (s+i.val))
    (B : Finset (Fin 8)) (b : Fin 11) (x : Rank8 b) :
    rowTest8 r B b s x = rowTest8 v B b s x := by
  unfold rowTest8
  apply congrArg avg
  funext y
  apply congrArg Masks.ind
  apply propext
  have e (i : Fin 8) (l : s ≤ i.val) (u : i.val<s+4) : r.atSlot i.val = v.atSlot i.val := by
    simpa only [Nat.add_sub_of_le l] using h ⟨i.val-s,by omega⟩
  constructor <;> intro z i hi l u
  · simpa only [e i l u] using! z i hi l u
  simpa only [e i l u] using! z i hi l u
def halfBits8 (r : Run) : ℚ := 1 / 2^(min r.finalBit8 4-min r.first8 4)
def lastTest8 (r : Run) (B : Finset (Fin 8)) (x : Rank8 10) :=
  avg fun y => Masks.ind (∀ i ∈ B, 4 ≤ i.val → i.val < 8 →
    let t := 36+i.val
    let d := digitAt 10 x t
    ¬ d < (r.atSlot (i.val-4)).bid d (digitAt 10 y t))
theorem tailSame8 {r v : Run} (h : ∀ i : Fin 4,r.atSlot (4+i.val)=v.atSlot i.val)
    (B : Finset (Fin 8)) (x : Rank8 10) :
    rowTest8 r B 10 4 x = lastTest8 v B x := by
  unfold rowTest8 lastTest8
  apply congrArg avg
  funext y
  apply congrArg Masks.ind
  apply propext
  have e (i : Fin 8) (l : 4 ≤ i.val) : r.atSlot i.val = v.atSlot (i.val-4) := by
    simpa only [Nat.add_sub_of_le l] using h ⟨i.val-4,by omega⟩
  constructor <;> intro z i hi l u
  · simpa only [e i l] using! z i hi l u
  simpa only [e i l] using! z i hi l u
theorem halfEq8 {z : Leg8} (ok : compatible8 z) :
    bits8 (combine8 z).2.1 = halfBits8 z.2.1 * halfBits8 z.2.2.1 := by
  rw [bits8,ok.1,pow_add,halfBits8,halfBits8,one_div,one_div,one_div,mul_inv]
#print axioms tailSame8

def exponent8 (z : Leg8) : Degree8 :=
  if z.2.2.2 then if z.2.2.1=.dark then (0,0,1) else (0,1,0)
  else if z.1 ∧ z.2.1=.dark ∧ z.2.2.1=.dark then (1,0,0) else 0
def degreeFast8 (z : Pick8) : Degree8 :=
  (if z.1=true ∧ z.2.1=.dark ∧ ¬ z.2.2=true then 1 else 0,
   if z.2.2=true ∧ (z.2.1.atSlot 7).live=true then 1 else 0,
   if z.2.2=true ∧ ¬ (z.2.1.atSlot 7).live=true then 1 else 0)
theorem exponentEq8 : ∀ c : Bool, ∀ z ∈ legs8 c,degreeFast8 (combine8 z)=exponent8 z := by
  decide +kernel
def legSeries8 (c : Bool) (p : ℚ) (f g : Run → ℚ) : Series8 :=
  ((legs8 c).map (fun z => AddMonoidAlgebra.single (exponent8 z)
    ((if z.1 then p else 1) * f z.2.1 * g z.2.2.1))).sum
def firstFee8 (B : Finset (Fin 8)) (a : Rank8 9) (r : Run) :=
  halfBits8 r * rowTest8 r B 9 0 a
def secondFee8 (B : Finset (Fin 8)) (b : Rank8 10) (r : Run) :=
  halfBits8 r * lastTest8 r B b
theorem legEq8 (g : Status) (B : Finset (Fin 8)) (a : Rank8 9) (b : Rank8 10) :
    kernel8 g B a b = legSeries8 g.live (density g) (firstFee8 B a) (secondFee8 B b) := by
  rw [kernel8,←choicesEq8,List.sum_toFinset _ (legsUnique _),List.map_map,legSeries8]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  have ok := legsOk _ _ hz
  have d : deg8 (combine8 z)=exponent8 z := exponentEq8 _ _ hz
  have e : ∀ i : Fin 4,(combine8 z).2.1.atSlot (0+i.val)=z.2.1.atSlot (0+i.val) :=
    fun i => by simpa using (ok.2 i).1
  simp only [Function.comp_apply,d,halfEq8 ok,rowSame8 e B 9 a,
    tailSame8 (fun i => (ok.2 i).2) B b,firstFee8,secondFee8]
  congr 1
  change _ * (if z.1 then density g else 1) * _ = _
  ring
#print axioms legEq8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
