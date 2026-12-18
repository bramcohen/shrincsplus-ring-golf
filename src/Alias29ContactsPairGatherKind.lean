import Alias29ContactsPairGatherRead
import Alias29ContactsPairGatherCap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000

def widthAt (a : Fin 6) := if a.val=2 then 32 else if a.val=3 then 64 else 16
def blockAt (a : Fin 6) := if a.val=0 then 0 else if a.val=4 then 2 else if a.val=5 then 9 else 1
def kindAt (u b : ℕ) : Fin 6 := if b=0 then 0 else if b=1 then
  (if u=16 then 1 else if u=32 then 2 else 3) else if b<8 then 4 else 5

structure SameAxes (u b x y : ℕ) : Prop where
  start : starts u b=starts x y
  alphabet : Paths.lookup b=Paths.lookup y
  range : radix b=radix y
  height : cap b=cap y

theorem chosen (u b : ℕ) : SameAxes u b (widthAt (kindAt u b)) (blockAt (kindAt u b)) := by
  unfold kindAt
  split_ifs <;> constructor <;> simp [starts,widthAt,blockAt,Paths.lookup,radix,cap, *] <;>
    first | omega | rfl | (split_ifs <;> first | omega | rfl)

theorem certified : ∀ a : Fin 6, PairLite.small (widthAt a) (blockAt a) = true := by
  intro a
  fin_cases a
  · exact PairLite.limited00
  · exact PairLite.limited10
  · exact PairLite.limited20
  · exact PairLite.limited30
  · exact PairLite.limited40
  · exact PairLite.limited50

variable {u b x y : ℕ} (a : SameAxes u b x y)
include a

theorem digitCongr (i j p q : ℕ) : cnt b i j p q = cnt y i j p q := by
  simp only [cnt,chunk,Paths.packed,a.range,a.alphabet]

theorem measureCongr (i j p q : ℕ) : fastMass b i j p q = fastMass y i j p q := by
  simp only [fastMass,projChunk,projectAll,a.range,a.height,a.alphabet]

theorem chamberCongr (k : ℕ) (n : Bool → ℕ) (v : Bool) (R : ℕ) (m d : Masks.Mask) :
    calcSum u b k n v R m d = calcSum x y k n v R m d := by
  simp only [calcSum,projectTotal,measureCongr a,calcOrient,calcTerm,center,offer0,offer1,
    offer2,offer3,reserve,a.start,a.range,a.height,digitCongr a]
  rfl
theorem natCongr (k : ℕ) (n : Bool → ℕ) (v : Bool) (R : ℕ) (m d : Mask) :
    natCode u b k n m v d R = natCode x y k n m v d R := by
  simp only [natCode,rankEvalEq,calcSumEq,chamberCongr a]

theorem channelCongr (k : ℕ) (n : Bool → ℕ) (i o : Bool) (tag : Fin 3) (R : ℕ) :
    channelEval u b k n false i o tag R = channelEval x y k n false i o tag R := by
  simp only [channelEval,evalAt,Bool.false_eq_true,if_false,natCongr a]
#print axioms chosen
#print axioms channelCongr
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
