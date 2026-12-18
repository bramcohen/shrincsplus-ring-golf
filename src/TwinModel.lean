import PulseKernel
import SiblingModel
namespace Short2755.Primary.Trio.Track.Sibling
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint (offset nextOffset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

open Block
variable (x : Phys) (seven : Bool) (t : Fin 14)


def symbolGrant (a : Block.Symbol) : Vec := fun d =>
  if row (slotAt t)=13 ∧ d.val=2 then topDigit (slotAt t) d else emit t a.1 a.2 d

def symbolFlag (a : Block.Symbol) :=
  if t.val=13 then tipHit a.1 true ∨ tipHit a.1 false else outFlag t a.1

theorem bothFlags (v : Path) (w : Word) (h : ordinaryTarget x seven) :
    symbolFlag t (plan x v t,w) ↔ leaves x v t := by
  by_cases e : t.val=13
  · have z : t=13 := Fin.ext e
    subst t
    simp only [symbolFlag,leaves,if_pos (by decide : (13 : Fin 14).val=13),endFlags _ _ h]
    cases decide (lastBit v=lastBit (liftPath x)) <;> simp
  rw [symbolFlag,leaves,if_neg e,if_neg e]
  exact outValue x v t h

variable {q : ℕ} (I M : Finset (Fin q))

def pulseAlphabet : Alphabet q where
  A := fun _ => Symbol
  finite := fun _ => inferInstance
  G := fun _ => symbolGrant t
  P := fun j => chargeSymbol seven t (role I M j)
  F := fun _ => symbolFlag t
  code := fun _ v w => (plan x v t,w)
  nn := fun _ _ => chargePositive _ _ _ _

theorem planModel (h : ordinaryTarget x seven) (early : t.val<2 → M=∅) :
    Models x seven t I M (pulseAlphabet x seven t I M) := by
  constructor
  · intro j v u _ _ w y eq
    change (plan x v t,w)=(plan x u t,y) at eq
    obtain ⟨p,b⟩ := Prod.mk.inj eq
    rw [←planScript,←planScript,p,b]
    exact ⟨rfl,rfl⟩
  · intro j v _ w
    change symbolGrant t (plan x v t,w) = _
    funext d
    simp only [symbolGrant,send,grantValue x v t h w]
  · intro j v _ w
    exact bothFlags x seven t v w h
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
end Short2755.Primary.Trio.Track.Sibling
