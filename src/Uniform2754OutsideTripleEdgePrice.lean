import Uniform2754OutsideTripleEdgePhysical
import Uniform2754OutsideTripleWindowBill
import Uniform2754OutsideTripleEdgeBound
import Uniform2754OutsideTripleResidualSplit
import Uniform2754OutsideTripleMajorGate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
noncomputable section
open Finset Contacts Batch Function Tensor Repair Paths Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {k : Fin 3} {t n : ℕ}

def forecastG (n : ℕ) := Wave.window n (cap n) 35 1024

theorem preserve {a a' : Bucket n} {r : Ticket} {S : Finset (Fin n)} {b g : ℕ}
    (h : Chain k r a S b g)
    (eq : ∀ i u, u ≤ 10 → (Event.path k (a i)).site u = (Event.path k (a' i)).site u) :
    Chain k r a' S b g := by
  induction h with
  | finish u v => exact .finish u v
  | step mem lo up gap cost hi hit _ ih =>
    refine .step mem lo up gap cost hi ?_ ih
    unfold At at hit ⊢
    have t := ((mem_tokens _).mp mem).1
    rwa [←eq _ _ (by omega)]

def fixedW (k : Fin 3) (r : Ticket) (a : Bucket n) :=
  Masks.ind (Chain k r a univ 0 (forecastG n) ∧ serves k r (tag k ∘ a))

theorem fixedSame (hj : 20 ≤ t) (ht : t ≤ 23)
    (r : Ticket) (a : Bucket n) (l : Fin n) (x y : Ticket)
    (h : retained k t x = retained k t y) :
    fixedW (n:=n) k r (update a l x) = fixedW (n:=n) k r (update a l y) := by
  have d : tag k ∘ update a l x = tag k ∘ update a l y := by
    funext b
    by_cases eq : b=l
    · subst b; simp only [comp_apply,update_self,sameTag h ht]
    simp only [comp_apply,update_of_ne eq]
  unfold fixedW
  rw [d]
  apply congrArg Masks.ind
  apply propext
  refine and_congr ⟨fun p => preserve p ?_,fun p => preserve p ?_⟩ Iff.rfl
  all_goals
    intro i u hu
    by_cases eq : i=l
    · subst i; simp only [update_self]; apply prior (t:=t) <;> first | exact h | exact h.symm | omega
    simp only [update_of_ne eq]
theorem fixedRepair (hj : 20 ≤ t) (ht : t ≤ 23) (hn : n ≤ 28)
    (r : Ticket) :
    mass (fixedW (n:=n) k r) (fun a => repair t k n a r) ≤
      (678/1000000) * ∑ a,fixedW (n:=n) k r a := by
  have nn : ∀ a,0 ≤ fixedW (n:=n) k r a := fun _ => indNN _
  have affordableAll (e : Token) (he : e ∈ tokens) :
      affordable k t r (fixedW (n:=n) k r) e := by
    refine ⟨fun _ => 1/2047,fun _ => by norm_num,?_,?_⟩
    · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have b : (n:ℚ) ≤ 28 := by exact_mod_cast hn
      linarith only [b]
    intro l
    have lim := ((mem_tokens _).mp he).1
    refine stable (s:=t-10+e.1) (by omega) (by omega) nn ?_
    intro a x y _ h
    exact (fixedSame hj ht r a l x y (Window.keep h (by omega) (by omega) (by omega))).le
  let P : Budget k t r (fixedW (n:=n) k r) :=
    ⟨fun L => mass (fixedW (n:=n) k r) (realizes k t r L),fun _ => le_rfl,
      fun ok e he => poolRow nn ok (affordableAll e he)⟩
  have h := conditional nn P (by omega) hn
  rw [←emptyHistory k t r (fixedW (n:=n) k r)]
  exact h

set_option linter.constructorNameAsVariable false in
theorem fixedContact (r : Ticket) (i : Fin n) (b : Bool) :
    mass (fixedW (n:=n) k r) (fun a => contactAt k r b (a i)) ≤
      1/2047 * ∑ a, fixedW (n:=n) k r a := by
  have nn : ∀ a,0 ≤ fixedW (n:=n) k r a := fun _ => indNN _
  unfold mass
  apply pivot_bound _ _ i
  intro a
  simp only [update_self]
  refine disjointCharge (contactAt k r b) (Window.same k 12) (fun x => fixedW (n:=n) k r (update a i x))
    (1/2047) (fun _ => nn _) (by norm_num) ?_ ?_
  · intro x y z px py u w
    apply Window.unique u w (by decide)
    unfold contactAt at px py
    have h := Geometry.childInjective (eqChild _ _ _ _ (px.symm.trans py))
    apply Fin.ext
    unfold Geometry.same at h
    change ((Event.path k x).site 23).val = ((Event.path k y).site 23).val
    omega
  intro x _
  rw [←sum_filter]
  have e : (∑ z ∈ univ.filter (Window.same k 12 x), fixedW (n:=n) k r (update a i z)) =
      ∑ _z ∈ univ.filter (Window.same k 12 x), fixedW (n:=n) k r (update a i x) := by
    apply sum_congr rfl
    intro z hz
    rw [mem_filter] at hz
    exact (fixedSame (k:=k) (t:=22) (by omega) (by decide) r a i x z
      (Window.keep (k:=k) (s:=12) (t:=22) (x:=x) (y:=z) hz.2 (by decide) (by decide) (by decide))).symm
  rw [e,sum_const,nsmul_eq_mul]
  have c : (2047:ℚ) ≤ (univ.filter (Window.same k 12 x)).card := by
    exact_mod_cast Window.count k (s:=12) (by decide) x
  exact le_trans (le_of_eq (by ring :
    fixedW (n:=n) k r (update a i x) = 1/2047*(2047*fixedW (n:=n) k r (update a i x))))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c (nn _)) (by norm_num))

theorem fixedCover (hn : n ≤ 28) (r : Ticket) (a : Bucket n)
    (h : deepAt 0 k n a r) :
    fixedW (n:=n) k r a = 1 ∧ (repair 23 k n a r ∨ ∃ i b,contactAt k r b (a i)) := by
  have reg : regularHit k n a r := h.1
  constructor
  · have u := physical h hn
    have g := (serves_iff k r a).mpr reg.2
    unfold fixedW Masks.ind forecastG
    rw [if_pos (And.intro u g)]
  by_cases f : repair 23 k n a r
  · exact Or.inl f
  obtain ⟨i,hi⟩ := TwoCut.contact 23 (by decide) reg (fun e => f e.1)
  rcases hi with l|l
  · exact Or.inr ⟨i,false,l⟩
  exact Or.inr ⟨i,true,l⟩

theorem fixedMean (hn : n ≤ 28) (r : Ticket) :
    (avg fun a => Masks.ind (deepAt 0 k n a r)) ≤
      (678/1000000 + 2*n/2047) * avg (fixedW (n:=n) k r) := by
  let W := fixedW (n:=n) k r
  let B := fun (z : Fin n × Bool) (a : Bucket n) => contactAt k r z.2 (a z.1)
  have h := unionCost (fun a => deepAt 0 k n a r) (fun a => repair 23 k n a r) B W
    (fun _ => indNN _) (by
      intro a hit
      obtain ⟨paid,rep|⟨i,b,yes⟩⟩ := fixedCover hn r a hit
      · exact ⟨paid,Or.inl rep⟩
      exact ⟨paid,Or.inr ⟨(i,b),yes⟩⟩)
  unfold avg
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have c := sum_le_sum (s:=univ) (fun z : Fin n × Bool => fun _ =>
    fixedContact (k:=k) r z.1 z.2)
  refine h.trans ((add_le_add (fixedRepair (k:=k) (t:=23) (by decide) (by decide) hn r) c).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat]
  ring
end
noncomputable section
open Finset Contacts Batch Tensor Repair Paths Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 6400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096

def front (n : ℕ) : ℚ := (value 0:ℚ) * (ratio^(forecastG n) * deplete n) / base
def factor (n : ℕ) : ℚ := (678/1000000 + 2*n/2047) * front n

theorem guarded (k : Fin 3) (n : ℕ) (r : Ticket) :
    avg (fixedW k r : Bucket n → ℚ) ≤ front n * avg (fun a => Masks.ind (guardEvent k n a r)) := by
  let W (a : Bucket n) := Masks.ind (serves k r (tag k ∘ a))
  have nn : ∀ a, 0 ≤ W a := fun _ => indNN _
  have u : mass W (need k r univ [] 0 (forecastG n)) = ∑ a : Bucket n,fixedW k r a := by
    unfold mass
    apply sum_congr rfl
    intro a _
    by_cases h : Chain k r a univ 0 (forecastG n) <;> simp [h,W,fixedW,need,realizes,Masks.ind]
  have guard : (∑ a,W a) = ∑ a : Bucket n,Masks.ind (guardEvent k n a r) := by
    apply sum_congr rfl
    intro a _
    unfold W
    rw [serves_iff]
  have lim := continued (k:=k) (r:=r) nn
    (fun ok => history (Repair.terminal k (t:=0) (by decide) r)
      (fun z => Masks.ind (serves k r z)) (fun _ => indNN _) ok)
    0 (forecastG n) (by decide) .start
  rw [u,guard,card_univ,Fintype.card_fin,List.length_nil,pow_zero,mul_one] at lim
  unfold avg front
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num [base] : (0:ℚ)<base),mul_comm _ (base:ℚ)]
  simpa only [mul_assoc] using lim

theorem cost (k : Fin 3) (n : ℕ) (hn : n ≤ 28) :
    occurrenceCost (deepAt 0) k n ≤ factor n * (Load.unitCap k * guardOnly n) := by
  have b (r : Ticket) : (avg fun a => Masks.ind (deepAt 0 k n a r)) ≤
      factor n * avg (fun a => Masks.ind (guardEvent k n a r)) := by
    rw [factor,mul_assoc]
    exact (fixedMean hn r).trans (mul_le_mul_of_nonneg_left (guarded k n r) (by positivity))
  have h : occurrenceCost (deepAt 0) k n ≤ factor n * occurrenceCost guardEvent k n := by
    rw [occurrenceCost,occurrenceCost,avgTimes,avgTimes (Load.unitCap k)
      (fun a => avg (fun r => Masks.ind (guardEvent k n a r))),
      mul_left_comm (factor n),Paired.swapAvg,Paired.swapAvg
        (fun a r => Masks.ind (guardEvent k n a r)),←avgTimes (factor n)]
    exact mul_le_mul_of_nonneg_left (avgMono b) (Load.capPos _)
  have nn : 0 ≤ factor n := by
    have pos := zero_le_one.trans (depOne n)
    unfold factor front ratio
    positivity
  exact h.trans (mul_le_mul_of_nonneg_left (pureGuard k n) nn)

def first : Rates := fun k i => if 3 ≤ i.val+1 ∧ Major.threshold k.val 0 ≤ i.val+1
    then factor (i.val+1) * (Load.unitCap k * guardOnly (i.val+1)) else 0

theorem numeric : tableCost first ≤ 9199/10^9 := by decide +kernel

theorem checked : tableCost (edgeRow 0) ≤ 9199/10^9 := by
  apply le_trans _ numeric
  apply tableMono
  intro k i
  have ok : edge 0 := Or.inl rfl
  by_cases h : 3 ≤ i.val+1
  · by_cases t : Major.threshold k.val 0 ≤ i.val+1
    · simp only [edgeRow,first,ok,h,t,true_and,if_true]
      exact cost k (i.val+1) (by omega)
    simp only [edgeRow,first,ok,h,t,true_and,if_false,if_true]
    exact (Major.zero (j:=0) (k:=k) (not_le.mp t)).le
  simp [edgeRow,first,h]

def late : ℚ := ∑ j : Fin 44,
  if 32 ≤ j.val then smallBill (occurrenceCost (deepAt j.val)) else 0

theorem edgeSplit : outsideEdge = tableCost (edgeRow 0) + late := by
  unfold outsideEdge late
  have single : (∑ j : Fin 44, if j=0 then tableCost (edgeRow j) else 0) = tableCost (edgeRow 0) := by simp
  rw [←single,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j=0
  · subst j; simp
  have ne : j.val ≠ 0 := fun eq => h (Fin.ext eq)
  rw [if_neg h,zero_add]
  by_cases t : 32 ≤ j.val
  · rw [if_pos t]
    have ed : edge j := Or.inr t
    unfold smallBill
    apply congrArg tableCost
    funext k i
    by_cases b : 3 ≤ i.val+1
    · simp [edgeRow,ed,b]
    have u : Major.threshold k.val j.val = 3 := by
      unfold Major.threshold
      split <;> omega
    have no : occurrenceCost (deepAt j.val) k (i.val+1) = 0 := Major.zero (by omega)
    simp [edgeRow,b,no]
  have none : ¬edge j := by unfold edge; omega
  simp [tableCost,edgeRow,none,t]

theorem edgeBound : outsideEdge ≤ 9199/10^9 + late := by
  rw [edgeSplit]
  exact add_le_add checked le_rfl
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
