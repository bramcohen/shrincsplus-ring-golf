import Uniform2754LatePrefixUnitReward

/-! Budgets for the three direct outcomes and for ordered pairs.
The two visits have the same continuation and share one summand. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
variable (s : State) (next : ℕ)

def visitMove (a : Bool) := Move.mk next false a.toNat s.pending .skip 1 0 true
def leaveMove (next : ℕ) (a : Bool) := Move.mk next false a.toNat true .leave 1 0 true
def joinMove (a : Bool) := Move.mk (next+1) false a.toNat s.pending .join 1 0 true
def pairMove (a c : Bool) := Move.mk next true (a.toNat+c.toNat) s.pending .skip 1 0 true

def directSum (near far : ℕ) (discount a : Bool) (F : Move → ℚ) :=
  (unitRate near + unitRate far) / 2 * F (visitMove s next a) +
  unitRate far / 2 * (if discount then 1 else 2) * F (leaveMove next a) +
  unitRate near / 2 * F (joinMove s next a)

def pairSum (inner outer : ℕ) (a c : Bool) (F : Move → ℚ) :=
  unitRate inner * unitRate outer * F (pairMove s next a c)

def directList (near far w : ℕ) (discount a : Bool) :=
  let d := s.center + 2
  [Move.mk next false a.toNat s.pending .skip (w*(near+far)) (d+49) true,
   Move.mk next false a.toNat true .leave (w*far) (d+48+discount.toNat) true,
   Move.mk (next+1) false a.toNat s.pending .join (w*near) (d+49) true]

def pairList (inner outer w : ℕ) (a c : Bool) :=
  [Move.mk next true (a.toNat+c.toNat) s.pending .skip (w*inner*outer) (s.center+2+96) true]

variable (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (m : Marks)

def normSum (l : List Move) := (2:ℚ)^s.center * (l.map (reward price r t f s m)).sum

theorem direct_sum (near far w : ℕ) (discount a : Bool) :
    normSum s price r t f m (directList s next near far w discount a) =
      (w:ℚ)/4 * directSum s next near far discount a (resume price r t f s m) := by
  simp only [normSum,directList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    normalize_reward,mul_add,←mul_assoc]
  rw [←Nat.mul_add,norm_half,norm_leave,norm_half]
  have add : unitRate (near+far) = unitRate near + unitRate far := by
    rw [unitRate,Nat.cast_add,add_div]; rfl
  rw [add]
  unfold directSum visitMove leaveMove joinMove unitMove
  ring

theorem pair_sum (inner outer w : ℕ) (a c : Bool) :
    normSum s price r t f m (pairList s next inner outer w a c) =
      (w:ℚ)/4 * pairSum s next inner outer a c (resume price r t f s m) := by
  simp only [normSum,pairList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    normalize_reward,←mul_assoc]
  rw [norm_pair,mul_assoc]
  rfl

#print axioms direct_sum
#print axioms pair_sum
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
