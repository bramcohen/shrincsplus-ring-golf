import Uniform2754ChainRepairTransfer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
open Paths
def weave (a b : Vector11) : Vector11 := fun i => if i.val<9 then a i else b i
def revise (x : Rank) (y : Vector11) : Rank :=
  splitRanks.symm (weave (splitRanks x).1 y,(splitRanks x).2)
def returnRank (x : Rank) (y : Vector11) := weave y (splitRanks x).1
theorem woven (x y : Vector11) : weave (weave x y) (weave y x)=x := by
  funext i
  unfold weave; split <;> rfl

theorem revised (x : Rank) (y : Vector11) : revise (revise x y) (returnRank x y)=x := by
  simp only [revise,returnRank,Equiv.apply_symm_apply,woven]
  exact splitRanks.symm_apply_apply x

theorem returnedRank (x : Rank) (y : Vector11) :
    returnRank (revise x y) (returnRank x y)=y := by
  simp only [returnRank,revise,Equiv.apply_symm_apply,woven]

def vectorAt {H : Type} (R : Paired.Ranks H) (j : H) : Vector11 := fun i => R.1 i j

def switchRanks (T : Finset (Fin n)) (v : DrawRanks n) (R : Paired.Ranks ↥T) : DrawRanks n :=
  (revise v.1 R.2,fun j => if m : j∈T then revise (v.2 j) (vectorAt R ⟨j,m⟩) else v.2 j)

def giveBack (T : Finset (Fin n)) (v : DrawRanks n) (R : Paired.Ranks ↥T) : Paired.Ranks ↥T :=
  (fun i j => returnRank (v.2 j.val) (vectorAt R j) i,returnRank v.1 R.2)
def circuit (T : Finset (Fin n)) (x : DrawRanks n × Paired.Ranks ↥T) :=
  (switchRanks T x.1 x.2,giveBack T x.1 x.2)

theorem circuited (T : Finset (Fin n)) : Function.Involutive (circuit T) := by
  rintro ⟨v,R⟩
  refine Prod.ext (Prod.ext (revised _ _) ?_) (Prod.ext ?_ (returnedRank _ _))
  · funext j
    by_cases l : j∈T
    · simp only [circuit,switchRanks,dif_pos l]
      exact revised _ _
    simp only [circuit,switchRanks,dif_neg l]
  funext i j
  simp only [circuit,giveBack,switchRanks,dif_pos j.property]
  exact congrFun (returnedRank (v.2 j.val) (vectorAt R j)) i
#print axioms circuited
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

