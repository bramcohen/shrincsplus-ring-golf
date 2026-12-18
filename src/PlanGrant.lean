import PlanTip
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

variable (x : Phys) (v : Path) {seven : Bool}

def grantFull (t : Fin 14) (p : Plan) (d : ℕ) :=
  if t.val=13 ∧ d=2 then tipHit p false
  else if t.val=13 ∧ d=1 then opposite p else full (atD p d)

def grantWord (t : Fin 14) (p : Plan) (d : ℕ) :=
  if t.val=13 ∧ d=2 then tipHit p true else offers (atD p d)

def emit (t : Fin 14) (p : Plan) (w : Word) : Vec := fun d =>
  if d.val<width 16 t then
    if grantFull t p d then topDigit (slotAt t) d else
      if grantWord t p d then digit (slotAt t) w d + 1 else 0
  else 0

theorem finalPair :
    (gratis x v 13 2 ↔ lowPos v%256 = wanted x%256 ∧ lastBit v ≠ lastBit (liftPath x)) ∧
    (sends x v 13 2 ↔ lowPos v%256 = wanted x%256 ∧ lastBit v = lastBit (liftPath x)) := by
  have m := lastSmall v
  have n := lastSmall (liftPath x)
  unfold gratis sends wanted
  rw [(endRead v).2,(endRead (liftPath x)).2]
  change ((finishAt v = _ ∨ _) ↔ _) ∧ _
  rw [(endRead v).1]
  omega

theorem grantEquiv (t : Fin 14) (h : ordinaryTarget x seven) (d : ℕ) (hd : d<width 16 t) :
    (grantFull t (plan x v t) d ↔ gratis x v t d) ∧
    (grantWord t (plan x v t) d ↔ sends x v t d) := by
  by_cases e : t.val=13 ∧ d=2
  · obtain ⟨k,rfl⟩ := e
    have z : t=13 := Fin.ext k
    subst t
    rw [grantFull,grantWord,if_pos (by decide : (13:Fin 14).val=13 ∧ (2:ℕ)=2),
      if_pos (by decide : (13:Fin 14).val=13 ∧ (2:ℕ)=2),endFlags _ _ h,endFlags _ _ h]
    simpa only [Ne,show (13:Fin 14).val=13 from rfl,decide_eq_false_iff_not,decide_eq_true_eq] using
      And.intro (finalPair x v).1.symm (finalPair x v).2.symm
  have a : d < sizeAt t := by
    rw [sizeAt]
    split
    · rename_i k
      rw [k] at hd
      change d<3 at hd
      omega
    · exact hd
  have g := pairRead v t.isLt hd e
  have s := pairRead (liftPath x) t.isLt hd e
  constructor
  · rw [grantFull,if_neg e]
    split
    · rename_i m
      obtain ⟨z,rfl⟩ := m
      have r : t=13 := Fin.ext z
      subst t
      rw [oppositeFlag _ _ h,gratis]
      rw [show (13:Fin 14).val=13 from rfl,show pos 16 (tag v 0) 13 (1+1)=lowPos v from by unfold lowPos;rfl]
      change _ ↔ lowPos v=other x ∨ (13:ℕ)=13 ∧ 1=1 ∧ _
      exact ⟨fun u => .inr ⟨rfl,rfl,u⟩,fun u => u.elim (congrArg (·%256)) (fun z => z.2.2)⟩
    · rename_i z
      rw [localPulse _ _ _ _ a,sigAt,(pulseFacts _ _).2.2.1,gratis,g.1,s.2]
      exact ⟨Or.inl,fun u => u.elim id (fun k => (z ⟨k.1,k.2.1⟩).elim)⟩
  · rw [grantWord,if_neg e,localPulse _ _ _ _ a,sigAt,(pulseFacts _ _).2.2.2,sends,g.2,s.2]

theorem grantValue (t : Fin 14) (h : ordinaryTarget x seven) (w : Word) :
    emit t (plan x v t) w = grant x v (slotAt t) w := by
  funext d
  simp only [emit,grant,(sizeInfo t).2.2.2.2]
  split
  · rename_i hd
    have z := grantEquiv x v t h d hd
    simp only [power,z.1,z.2]
  · rfl

#print axioms grantValue
end
end Short2755.Primary.Trio.Track.Block
