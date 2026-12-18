import Alias29ContactsGuardLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 9500

variable {H X : Type} [Fintype H] [DecidableEq H]
def guardLaw (H : Type) [Fintype H] [DecidableEq H] : RateAudit.Law (H → Column) where
  wt _ := 1/(Fintype.card (H → Column):ℚ)
  pos _ := by positivity
  unit := by
    have a : 0 < (Fintype.card (H → Column):ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div,div_self a.ne']

theorem guardMean (f : (H → Column) → ℚ) : (guardLaw H).ev f = avg f := by
  rw [RateAudit.Law.ev,avg,sum_div]
  exact sum_congr rfl fun _ _ => by rw [guardLaw];dsimp only;ring

def guardData (p : H → Path) : GuardData (guardLaw H) (paths p) where
  g v c := PhysicalRanks.fraction ((fromRoute v).site 44) (couple ((fun j => (p j).site 44),c))
  m v := momentAt ((fromRoute v).site 44) (fun j => (p j).site 44) 1
  second v := momentAt ((fromRoute v).site 44) (fun j => (p j).site 44) 2
  obs _ _ := fractionPos ..
  firstBound v := by rw [guardMean];simp only [momentAt,pow_one,le_refl]
  secondBound v := by rw [guardMean];exact le_rfl

def ratio (q k : ℕ) := (q:ℚ)/k/(4*Moment.width)
theorem ratioPos (q k : ℕ) : 0 ≤ ratio q k := by
  have h : 0 < Moment.width := by decide +kernel
  unfold ratio
  positivity

variable (p : X → Path) (v : Word44)
def terms (x : ℚ) (hx : 0 ≤ x) (a : H → X) : Terms where
  m := (guardData (p ∘ a)).m v
  d := Paths.coeff (paths (p ∘ a)) (guardData (p ∘ a)) v
  x := x
  hm := momentPositive .. 
  hd := by
    have h : 0 ≤ (guardData (p ∘ a)).second v := momentPositive ..
    have h' : 0 < Moment.width := by decide +kernel
    unfold Paths.coeff
    positivity
  hx := hx

theorem tie (a : H → X) (x : Word44 → ℚ) (hx : ∀ j, 0 ≤ x j) :
    value p v (terms p v (x v) (hx v)) a 0 16 =
    avg (fun y : Strip H => (localPrefix (paths (p ∘ a)) (stripDigits y)
      (fun _ _ => false) (guardData (p ∘ a)) x hx).bound v) := by
  simp_rw [prefixEq]
  rfl

variable {p v} {u : ℕ} {key : X → Fin u} {S : H → Finset X} {M : H → ℚ}
  {g : H → Stage} (o : Overlay 11 g)

omit [DecidableEq H] in
theorem finalSize (old : ∀ j, History p key (fromRoute v) (S j) 11 (M j) (g j))
    (a : H → X) (h : ∀ j, a j ∈ S j) :
    finalCount (paths (p ∘ a)) v = o.count.k := by
  rw [finalEq,Tapes.count,Overlay.count,centers,card_eq_sum_ones,sum_filter]
  apply sum_congr rfl
  intro j _
  change (if (p (a j)).site 44 = (fromRoute v).site 44 then 1 else 0) = _
  rw [if_congr ((old j).1 (a j) (h j)) rfl rfl]

def endPrice (q : ℕ) (x : ℚ) (s : Count) (i : ℕ) :=
  let m := quoteRate q s false
  let d := quoteRate q s true * ratio q s.k * Lanes.factor i
  if i=0 ∨ s.k=0 then m*x else quote m d x

theorem closed (old : ∀ j, History p key (fromRoute v) (S j) 11 (M j) (g j))
    (a : H → X) (h : ∀ j, a j ∈ S j) (x : ℚ) (hx : 0 ≤ x) (i : ℕ) :
    let y := (fromRoute v).site 44
    let m := momentAt y (sitesOf p a) 1
    let d := momentAt y (sitesOf p a) 2 * ratio (Fintype.card H) o.count.k * Lanes.factor i
    value p v (terms p v x hx) a 11 i =
    if i=0 ∨ o.count.k=0 then m*x else quote m d x := by
  have l : fullFrom (p ∘ a) (fromRoute v) 11 ↔ o.count.k≠0 := by
    refine Iff.trans ?_ (liveCount (p ∘ a) (fromRoute v) o (fun j => (old j).1 (a j) (h j)))
    exact ⟨fun t => t _ le_rfl le_rfl,fun t _ d e => by rwa [show _ = 4*11 from le_antisymm e d]⟩
  let : Nonempty (Strip H) := ⟨fun j _ => ⟨0,(Paths.limits _).1⟩⟩
  unfold value balance score sitesOf
  simp only [future,show 11-11=0 by decide,List.range'_zero,List.map_nil,
    l,avgConst,Lanes.pay,Lanes.mass,Lanes.cost,List.prod_nil,List.sum_nil,mul_one,pow_zero]
  simp only [terms,Paths.coeff,guardData,Function.comp_apply,finalSize o old a h,ratio]
  by_cases e : o.count.k=0
  · simp [e]
  simp only [e,ne_eq,not_false_eq_true,if_true,or_false]
  split
  · rfl
  congr 2
  ring

#print axioms tie
#print axioms closed
end
end Short2755.Primary.RootGame.Alias29.Reentry
