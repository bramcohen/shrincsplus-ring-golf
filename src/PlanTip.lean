import TinyPlan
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

theorem distinctPair (h : ordinaryTarget x seven) : wanted x%256 ≠ other x%256 := by
  have e : wanted x ≠ other x := by rw [wanted,preChild,preSibling];exact disjointBits _
  obtain ⟨d,l,r,u⟩ := difference x
  have a := h.1
  have b := h.2.1
  have m : ((wanted x:ℤ)-other x)/2049=0 ∨ ((wanted x:ℤ)-other x)/2049= -1 := by omega
  rcases m with m|m <;> interval_cases d <;> omega

def tipHit (p : Plan) (b : Bool) :=
  p.2=some (1,b) ∨ (p.2=some (0,b) ∧ feeds (atD p 1))
def opposite (p : Plan) := full (atD p 1) ∨ ∃ b, p.2=some (2,b)

theorem flagPair : (feeds (atD (plan x v 13) 1) ↔ lowPos v=wanted x) ∧
    (full (atD (plan x v 13) 1) ↔ lowPos v=other x) := by
  rw [localPulse _ _ _ _ (by decide : 1 < sizeAt 13)]
  change (feeds (sigAt x v 42) ↔ _) ∧ (full (sigAt x v 42) ↔ _)
  rw [sigAt,(pulseFacts _ _).2.1,(pulseFacts _ _).2.2.1,wanted,preChild,preChild,preSibling]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem endFlags (h : ordinaryTarget x seven) (b : Bool) :
    tipHit (plan x v 13) b ↔
    lowPos v%256=wanted x%256 ∧ decide (lastBit v=lastBit (liftPath x))=b := by
  rw [tipHit,(flagPair _ _).1]
  have z := distinctPair _ h
  simp only [plan,show (13:Fin 14).val=13 from rfl,if_true,codeTip,exactEnd]
  by_cases a : lowPos v=wanted x
  · simp [a]
  by_cases c : lowPos v=other x
  · simp [c,Ne.symm z,show other x≠wanted x by rwa [c] at a]
  simp only [a,c,if_false,and_false,or_false]
  split_ifs <;> simp_all

theorem oppositeFlag (h : ordinaryTarget x seven) :
    opposite (plan x v 13) ↔ lowPos v%256=other x%256 := by
  rw [opposite,(flagPair _ _).2]
  have z := distinctPair _ h
  simp only [plan,show (13:Fin 14).val=13 from rfl,if_true,codeTip,exactEnd]
  by_cases a : lowPos v=wanted x
  · simp [a,z,show wanted x ≠ other x by intro e;exact z (congrArg (·%256) e)]
  by_cases c : lowPos v=other x
  · simp [c]
  simp only [a,c,false_or,if_false]
  split_ifs <;> simp_all

def outFlag (t : Fin 14) (p : Plan) :=
  if t.val=13 then tipHit p true else feeds (atD p (sizeAt t-1))

theorem outValue (t : Fin 14) (h : ordinaryTarget x seven) :
    outFlag t (plan x v t) ↔ active x v (t.val+1) := by
  by_cases e : t.val=13
  · have z : t=13 := Fin.ext e
    subst t
    rw [outFlag,if_pos (by decide),endFlags _ _ h,decide_eq_true_eq,active,if_neg (by decide)]
    rfl
  have a := (sizeInfo t).1
  have u := (sizeInfo t).2.2
  have m : offset t+(sizeAt t-1)+1=offset (t.val+1) := by rw [←u.2.1 e];omega
  rw [outFlag,if_neg e,localPulse _ _ _ _ (by omega : sizeAt t-1 < sizeAt t),
    atFeeds _ _ _ (by omega),m,active,if_pos (show t.val+1<14 by omega)]

#print axioms outValue
#print axioms oppositeFlag
end
end Short2755.Primary.Trio.Track.Block
