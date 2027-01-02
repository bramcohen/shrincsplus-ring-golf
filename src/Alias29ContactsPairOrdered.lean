import Alias29ContactsPairScalar
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10200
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
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
