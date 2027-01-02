import Alias29ContactsPairVisible
import Alias29ContactsPairScalar
import Alias29ContactsPairGate
import Alias29ContactsPairLinear
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
section
section
open Contacts Finset PhysicalRanks
open scoped Classical
section
section
section
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I]
  (μ ν : H → I → ℚ) (f : H → I → End)

def both (a c : H → End) : H ⊕ H → End := Sum.elim a c
def augmented (b : End) :=
  Masks.average μ f (fun a => Masks.average ν f (fun c => Masks.ind (Guard (both a c) b)))

theorem addHelpers (b : End) (hp : ∀ j x, 0 ≤ μ j x) (hq : ∀ j x, 0 ≤ ν j x)
    (s : ∀ j, ∑ x,ν j x=1) :
    Masks.average μ f (fun a => Masks.ind (Guard a b)) ≤ augmented μ ν f b := by
  have t : (∑ y : H → I, ∏ j, ν j (y j))=1 := by
    rw [←Fintype.prod_sum ν];simp [s]
  apply sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => hp _ _)
  unfold Masks.average
  refine le_trans (le_of_eq (one_mul _).symm) ?_
  rw [←t,sum_mul]
  apply sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => hq _ _)
  simp only [Masks.ind]
  split
  · rename_i g
    simp only [Masks.splitGuard] at g ⊢
    apply le_of_eq
    symm;apply if_pos
    intro i;obtain ⟨j,h⟩ := g i;exact ⟨.inl j,h⟩
  split <;> norm_num

def silence (b : End) (m : Masks.Mask) (a : H → End) := ∏ j, Masks.silent (a j) b m
theorem expandBoth (b : End) (a c : H → End) :
    Masks.ind (Guard (both a c) b) =
      ∑ m : Masks.Mask, Masks.sign m * silence b m a * silence b m c := by
  rw [Masks.signedExpansion]
  apply sum_congr rfl
  intro m _
  rw [Fintype.prod_sum_type,←mul_assoc]
  rfl

theorem augmentedEq (b : End) :
    augmented μ ν f b =
      ∑ m : Masks.Mask, Masks.sign m *
        ∏ j, (∑ x, μ j x * Masks.silent (f j x) b m) *
             (∑ x, ν j x * Masks.silent (f j x) b m) := by
  unfold augmented
  simp_rw [expandBoth,Masks.avgSum]
  apply sum_congr rfl
  intro m _
  simp_rw [Masks.avgScale ν f]
  rw [prod_mul_distrib]
  let y := Masks.average ν f (silence b m)
  change Masks.average μ f (fun a => Masks.sign m * silence b m a * y) = _
  simp_rw [mul_right_comm (Masks.sign m) _ y]
  rw [Masks.avgScale]
  unfold y; rw [show silence b m = fun a : H → End => ∏ j, Masks.silent (a j) b m from rfl, Masks.avgProduct ν f (fun z => Masks.silent z b m), Masks.avgProduct μ f (fun z => Masks.silent z b m)]
  ring

#print axioms augmentedEq
#print axioms addHelpers
end

variable {H : Type} [Fintype H] [DecidableEq H]
 (w : Path) (g : H → Status) (l : H → Option Bool)

theorem outerSafe (d : Bool) (t : Column) (m : Masks.Mask) : fixedAvoid d true t m=1 := by
  rw [←exactAvoid 0]
  have n : ¬Support ((pairSite 0 d true).val - (0:Site).val : ℤ) := by
    rintro ⟨a,u,k⟩
    cases d <;> norm_num [Geometry.same,pairSite] at k <;> omega
  have p (j : Site × Column) :
      Masks.perColumn (fun s => if s=pairSite 0 d true then 1 else 0) j *
      Masks.silent (realize j.1 j.2) (realize 0 t) m =
      Masks.perColumn (fun s => if s=pairSite 0 d true then 1 else 0) j := by
    by_cases e : j.1=pairSite 0 d true
    · rw [e,Masks.outside _ n,mul_one]
    simp [Masks.perColumn,e]
  simp_rw [p]
  rw [drawSum];simp

def source (j : H) := mixed w (filled w g) l j

theorem sourceNonneg (j : H) (x : Site × Column) : 0 ≤ draws (source w g l) j x := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  unfold source mixed
  cases l j
  · exact (validFilled w g j).pos _
  rw [endMass];split <;> norm_num

theorem sourceNorm (j : H) : ∑ x, draws (source w g l) j x=1 := by
  rw [draws,drawSum]
  unfold source mixed
  cases l j
  · exact (validFilled w g j).total
  simp [endMass]

theorem sourceMean (j : H) (t : Column) (m : Masks.Mask) :
    (∑ x, draws (source w g l) j x * Masks.silent (decode j x) (realize (w.site 44) t) m) =
      discount (w.dir 43) t m (g j) (l j) := by
  unfold draws decode source mixed
  cases l j with
  | none =>
    simp only [endMass,discount,filled]
    rw [←onePrice (w.site 44)]
    have e := Masks.one realize (fun _ _ => rfl) (realize (w.site 44) t) m
      (fill (w.site 44) (g j).live.toNat (g j).guardRate) (g j).guardRate (fillFlat ..)
    simpa only [show (realize (w.site 44) t).x=w.site 44 from rfl,fillCenter] using e
  | some o => exact exactAvoid (w.site 44) (w.dir 43) o t m

#print axioms sourceMean
#print axioms outerSafe
end

variable {H : Type} [Fintype H] [DecidableEq H]
 (w : Path) (g : H → Status) (l : H → Option Bool)

def ghostRole (j : H) := if (l j).isSome then none else some true
def ghostFee (d : Bool) :=
  ∑ t : Column, PhysicalRanks.uniform t * ∑ m : Masks.Mask, Masks.sign m *
    (∏ j, discount d t m (g j) (l j) * discount d t m (g j) (ghostRole l j))

theorem addGhosts (d : Bool) : mixedCost g l d ≤ ghostFee g l d := by
  let a := signPath d
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (by norm_num [PhysicalRanks.uniform])
  have h := addHelpers (draws (source a g l)) (draws (source a g (ghostRole l))) decode
    (realize (a.site 44) t) (sourceNonneg a g l) (sourceNonneg a g (ghostRole l)) (sourceNorm a g (ghostRole l))
  rw [Masks.mean,augmentedEq] at h
  simp_rw [sourceMean] at h
  exact h

def withInner (d : Bool) :=
  ∑ t : Column, PhysicalRanks.uniform t * ∑ m : Masks.Mask, Masks.sign m *
    ((∏ j, PhysicalRanks.price (oneKey t m) (g j).live.toNat (g j).guardRate) * fixedAvoid d false t m)

theorem extraPair (e : Bool ↪ H) (d : Bool) :
    ghostFee g (lastRole e) d = withInner g d := by
  apply sum_congr rfl
  intro t _
  apply congrArg _
  apply sum_congr rfl
  intro m _
  apply congrArg _
  have z (j : H) : discount d t m (g j) (lastRole e j) *
      discount d t m (g j) (ghostRole (lastRole e) j) =
      PhysicalRanks.price (oneKey t m) (g j).live.toNat (g j).guardRate *
        (if j=e false then fixedAvoid d false t m else 1) := by
    unfold ghostRole lastRole
    by_cases a : j=e false <;> by_cases b : j=e true <;> simp [a,b,discount,outerSafe,mul_comm]
  simp_rw [z]
  rw [prod_mul_distrib]
  simp

theorem terminalIncrease (e : Bool ↪ H) (d : Bool) :
    mixedCost g (lastRole e) d ≤ withInner g d :=
  (addGhosts g _ d).trans_eq (extraPair g _ d)

#print axioms terminalIncrease
end

variable {H : Type} [Fintype H] [DecidableEq H]

def ordered : ((Bool ↪ H) ⊕ H) ≃ H × H where
  toFun := Sum.elim (fun e => (e false,e true)) (fun j => (j,j))
  invFun x := if h : x.1=x.2 then .inr x.1 else
    .inl ⟨fun d => if d then x.2 else x.1,by
      intro a b;cases a <;> cases b <;> simp [h,Ne.symm h]⟩
  left_inv x := by
    cases x with
    | inr h => simp
    | inl e =>
      dsimp only [Sum.elim_inl]
      rw [dif_neg (show e false ≠ e true from fun h => Bool.false_ne_true (e.injective h))]
      apply congrArg Sum.inl
      ext d;cases d <;> rfl
  right_inv x := by
    dsimp only
    split
    · rename_i t;exact Prod.ext rfl t
    rfl

theorem allPairs (f : H → ℚ) :
    (∑ e : Bool ↪ H, f (e false)*f (e true)) = (∑ j,f j)^2 - ∑ j,(f j)^2 := by
  apply eq_sub_of_add_eq
  have h := (ordered (H:=H)).sum_comp (fun y => f y.1 * f y.2)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at h
  simp only [sq,mul_sum,sum_mul]
  rw [sum_comm] at h
  exact h

variable (g : H → Status)
theorem assignment (e : Bool ↪ H) :
    (∏ j, endRate (g j) (lastRole e j)) =
      (g (e false)).pairRate * (g (e true)).pairRate := by
  have t (j : H) : endRate (g j) (lastRole e j) =
      (if j=e false then (g j).pairRate else 1) * (if j=e true then (g j).pairRate else 1) := by
    have y : e false ≠ e true := fun h => Bool.false_ne_true (e.injective h)
    by_cases h : j=e false
    · simp [lastRole,h,y,endRate]
    by_cases l : j=e true
    · simp [lastRole,h,l,endRate,Ne.symm y]
    simp [lastRole,h,l,endRate]
  simp_rw [t]
  rw [prod_mul_distrib]
  simp

def pairFee := (∑ j, (g j).pairRate)^2 - ∑ j, (g j).pairRate^2

theorem finalPair (d seen : Bool) :
    finalFee d true seen g ≤ pairFee g * withInner g d := by
  rw [pairFee,←allPairs (fun j => (g j).pairRate),sum_mul,finalFee,if_pos rfl]
  apply sum_le_sum
  intro e _
  rw [roleFee,assignment]
  exact mul_le_mul_of_nonneg_left (terminalIncrease g e d)
    (mul_nonneg (Status.pairPos _) (Status.pairPos _))

#print axioms finalPair
end

open Contacts Paths Finset PhysicalRanks
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status} {w : Window}

def fictive (a t : ℕ) := Status.released (11-a) 0 t true
def reserveStatus (w : Window) : Status := if w.z=4 then fictive 3 1 else .pending
def surrogate (p : Palette 11 g w) (j : H) :=
  p.assign Status.centered (fictive 1 1) (fictive 2) (fictive 3) (reserveStatus w) j

theorem guardMono (a i j : ℕ) (h : a=2 ∨ a=3) (l : 1 ≤ i) (t : i ≤ j) (m : j ≤ 4) :
    guard a i ≤ guard a j := by
  rcases h with rfl|rfl <;> unfold guard <;> split_ifs <;> omega

def pairNum (a t : ℕ) := enter a 0 t
def chargeAt (f : ℕ → ℕ → ℕ) (a t : ℕ) := (f a t:ℚ)/2048

variable (p : Palette 11 g w)
theorem sameLive (j : H) : (surrogate p j).live = (g j).live := by
  have v := (legalAge (p.h.reach.1 j)).1
  unfold surrogate Palette.assign
  by_cases h : j∈atAge 11 g 0
  · rw [if_pos h,v.mp (mem_filter.mp h).2];rfl
  have e : (g j).live=false := Bool.eq_false_iff.mpr fun t => h (mem_filter.mpr ⟨mem_univ _,v.mpr t⟩)
  rw [if_neg h,e];unfold reserveStatus;split_ifs <;> rfl

theorem pairHigher (j : H) :
    (g j).pairRate ≤ (surrogate p j).pairRate := by
  let v : ℚ := if w.z=4 then 2/2048 else 1/2048
  have z : (g j).pairRate = chargeAt pairNum (ageAt 11 (g j)) (badge (g j)) := by
    rw [terminalPair (p.h.reach.1 j)]
    split
    · rename_i l;rw [l];norm_num [chargeAt,pairNum,enter]
    rfl
  rw [z]
  refine le_trans (p.dominate (chargeAt pairNum) v ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j) ?_
  · intro a h i t _ l d
    apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℚ)≤2048)
    exact Nat.cast_le.mpr (monoEnter a 0 i t h l d)
  · intro;norm_num [chargeAt,pairNum,enter]
  · intro;norm_num [chargeAt,pairNum,enter]
  · intro;unfold v;split <;> norm_num [chargeAt,pairNum,enter]
  · unfold v;split <;> norm_num
  · norm_num [chargeAt,pairNum,enter]
  · intro;unfold v;split <;> norm_num [chargeAt,pairNum,enter]
  · intro h;norm_num [v,h,chargeAt,pairNum,enter]
  unfold surrogate Palette.assign v reserveStatus
  split_ifs <;> norm_num [chargeAt,pairNum,fictive,Status.pairRate,premium,enter]

theorem guardHigher (j : H) :
    (g j).guardRate ≤ (surrogate p j).guardRate := by
  let v : ℚ := if w.z=4 then 4/2048 else 1/2048
  rw [terminalGuard (p.h.reach.1 j)]
  refine le_trans (p.dominate (chargeAt guard) v ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j) ?_
  · intro a h i t e l d
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (guardMono a i t h e l d)) (by norm_num : (0:ℚ)≤2048)
  · intro;norm_num [chargeAt,guard]
  · intro;norm_num [chargeAt,guard]
  · intro;unfold v;split <;> norm_num [chargeAt,guard]
  · unfold v;split <;> norm_num
  · norm_num [chargeAt,guard]
  · intro;unfold v;split <;> norm_num [chargeAt,guard]
  · intro h;norm_num [v,h,chargeAt,guard]
  unfold surrogate Palette.assign v reserveStatus
  split_ifs <;> norm_num [chargeAt,fictive,Status.guardRate,premium,guard]
#print axioms pairHigher
#print axioms guardHigher
end

open Contacts Paths Finset PhysicalRanks
open scoped Classical
section
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status}
  {w : Window} (p : Palette 11 g w)

theorem moreMass (l : H → Option Bool) (d : Bool) :
    mixedCost g l d ≤ mixedCost (surrogate p) l d := by
  let a := signPath d
  have t (j : H) : Bounds (a.site 44) (filled a g j)
      (surrogate p j).live.toNat (surrogate p j).guardRate := by
    obtain ⟨x,y,z,k,_⟩ := validFilled a g j
    refine ⟨x,y,?_,fun s e => (k s e).trans (guardHigher p j),validGuard _⟩
    rw [sameLive];exact z
  have v := replace a (surrogate p) (filled a g) t l
  change mixedCost g l (a.dir 43) ≤ mixedCost (surrogate p) l (a.dir 43)
  rw [← mixedExact a g,← mixedExact a (surrogate p),momentEq]
  exact v

theorem moreRoles (l : H → Option Bool) (d : Bool) :
    roleFee g l d ≤ roleFee (surrogate p) l d := by
  have nz (j : H) : 0 ≤ endRate (g j) (l j) := by
    cases l j
    · exact zero_le_one
    exact Status.pairPos _
  have le (j : H) : endRate (g j) (l j) ≤ endRate (surrogate p j) (l j) := by
    cases l j
    · exact le_rfl
    exact pairHigher p j
  exact mul_le_mul (prod_le_prod (fun j _ => nz j) (fun j _ => le j))
    (moreMass p l d) (mixedPositive ..) (prod_nonneg (fun j _ => (nz j).trans (le j)))

theorem moreFinal (d i j : Bool) : finalFee d i j g ≤ finalFee d i j (surrogate p) := by
  unfold finalFee
  split_ifs
  · exact sum_le_sum fun _ _ => moreRoles p _ d
  · exact moreRoles p _ d
  exact le_rfl

def totalView {R : Type} [CommMonoid R] (w : Window) (q : ℕ) (F : Status → R) :=
  blockProduct w q (F .centered) (F (fictive 1 1))
    (fun t => F (fictive 2 t)) (fun t => F (fictive 3 t)) (F (reserveStatus w))

theorem viewProduct {R : Type} [CommMonoid R] (F : Status → R) :
    (∏ j, F (surrogate p j)) = totalView w (Fintype.card H) F := by
  unfold totalView
  apply p.factor
  intro j
  unfold surrogate Palette.assign
  split_ifs <;> rfl

def totalSum (w : Window) (q : ℕ) (F : Status → ℚ) :=
  (totalView w q (fun s => Multiplicative.ofAdd (F s))).toAdd

theorem viewSum (F : Status → ℚ) :
    (∑ j,F (surrogate p j)) = totalSum w (Fintype.card H) F := by
  rw [totalSum,←viewProduct p]
  simp

#print axioms moreFinal
#print axioms viewSum
end

variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status}
  {w : Window} (p : Palette 11 g w)

def lastFactor (w : Window) (q : ℕ) :=
  (totalSum w q Status.pairRate)^2 - totalSum w q (fun s => s.pairRate^2)

def terms (q : ℕ) (w : Window) (i d : Bool) :=
  ∑ t : Column, PhysicalRanks.uniform t * ∑ m : Masks.Mask, Masks.sign m *
    (totalView w q (fun s => PhysicalRanks.price (oneKey t m) s.live.toNat s.guardRate) *
      (if i then fixedAvoid d false t m else 1))

theorem termsTrue (d : Bool) :
    withInner (surrogate p) d = terms (Fintype.card H) w true d := by
  unfold withInner terms
  apply sum_congr rfl
  intro t _
  congr 1
  apply sum_congr rfl
  intro m _
  rw [←viewProduct p,if_pos rfl]

theorem termsFalse (d : Bool) :
    roleFee (surrogate p) (fun _ => none) d = terms (Fintype.card H) w false d := by
  simp only [roleFee,endRate,prod_const_one,one_mul,mixedCost,discount,terms,Bool.false_eq_true,
    ↓reduceIte,mul_one]
  apply sum_congr rfl
  intro t _
  congr 1
  apply sum_congr rfl
  intro m _
  rw [←viewProduct p]

def terminal (q : ℕ) (i j : Bool) (w : Window) :=
  avg fun d => if i then lastFactor w q * terms q w true d
               else if j then terms q w false d else 0

theorem terminalBound (h : Fits 11 g w) (i j : Bool) :
    average finalFee i j g ≤ terminal (Fintype.card H) i j w := by
  obtain ⟨p⟩ := colorAll h
  apply avgMono
  intro d
  apply le_trans (moreFinal p d i j)
  cases i
  · simp [finalFee,termsFalse]
  apply le_trans (finalPair (surrogate p) d j)
  rw [termsTrue p,pairFee,lastFactor,←viewSum p,←viewSum p,if_pos rfl]
#print axioms terminalBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
