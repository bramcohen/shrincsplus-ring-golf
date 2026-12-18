import PlanGrant
import PlanRecover
import PlanCharge
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint (offset nextOffset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
attribute [local irreducible] edge lowPos lastBit

abbrev Symbol := Plan × Word
variable (x : Phys) (seven : Bool) (t : Fin 14)

def validRole (t : Fin 14) (r : Role) (p : Plan) :=
  validPlan t p ∧ tapRole p=r ∧ (r=.start → 2≤t.val)

def chargeSymbol (seven : Bool) (t : Fin 14) (r : Role) (a : Symbol) :=
  if validRole t r a.1 then planPrice seven t a.1 / 255 else 0

theorem chargePositive (r : Role) (a : Symbol) : 0 ≤ chargeSymbol seven t r a := by
  rw [chargeSymbol];split
  · exact div_nonneg (planNN _ _ _) (by norm_num)
  · exact le_rfl

variable {q : ℕ} (I M : Finset (Fin q))

def pulseAlphabet : Alphabet q where
  A := fun _ => Symbol
  finite := fun _ => inferInstance
  G := fun _ a => emit t a.1 a.2
  P := fun j => chargeSymbol seven t (role I M j)
  F := fun _ a => outFlag t a.1
  code := fun _ v w => (plan x v t,w)
  nn := fun _ _ => chargePositive _ _ _ _

theorem validSymbol (h : ordinaryTarget x seven) (early : t.val<2 → M=∅)
    (v : Path) (j : Fin q) (c : compatible x t I M j v) :
    validRole t (role I M j) (plan x v t) := by
  refine ⟨validPhysical _ _ _ h,?_,?_⟩
  · unfold tapRole role
    by_cases e : affiliated (plan x v t)
    · rw [if_pos e,if_pos (c.1.mp ((physicalAff _ _ _).mp e))]
    have z := mt (physicalAff x v t).mpr e
    rw [if_neg e,if_neg (mt c.1.mpr z)]
    by_cases m : involves (plan x v t)
    · rw [if_pos m,if_pos (c.2.mp ⟨(physicalUse _ _ _).mp m,z⟩)]
    rw [if_neg m,if_neg (show j∉M from fun f => m ((physicalUse _ _ _).mpr (c.2.mpr f).1))]
  · intro s
    by_contra! u
    rw [role,early u] at s
    split_ifs at s <;> simp_all

theorem planModel (h : ordinaryTarget x seven) (early : t.val<2 → M=∅) :
    Models x seven t I M (pulseAlphabet x seven t I M) := by
  constructor
  · intro j v u _ _ w y eq
    change (plan x v t,w)=(plan x u t,y) at eq
    obtain ⟨p,b⟩ := Prod.mk.inj eq
    rw [←planScript,←planScript,p,b]
    exact ⟨rfl,rfl⟩
  · intro j v _ w
    exact grantValue x v t h w
  · intro j v _ w
    exact outValue x v t h
  · intro B j c w
    change _ ≤ _ * chargeSymbol seven t (role I M j) (plan x (B j) t,w)
    rw [chargeSymbol,if_pos (validSymbol _ _ _ _ _ h early _ _ c),←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have e := planLimit x B j seven t h
    rw [factorAt]
    by_cases y : j∈M
    · rw [if_pos (c.2.mpr y)] at e
      rw [if_pos y]; exact e
    rw [if_neg (mt c.2.mp y)] at e
    rw [if_neg y];exact e

#print axioms planModel
end
end Short2755.Primary.Trio.Track.Block
