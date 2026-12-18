import Uniform2754ChainOrderedProofNativeChunks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open _root_.Alias29.CDF
open _root_.Alias29 RapidRank
open _root_.Alias29.Radix

theorem absentDigit (k e l : ℕ) (i flag neg : Bool) (s : ℕ) (h : k+e+l<s) :
    digit (pair 8 2 k e l i flag) neg s = 0 := by
  let p := fun j : Bool => if j then l else e
  have eq : unsigned 8 2 0 k i p flag neg = pair 8 2 k e l i flag neg := by
    funext x
    exact sumBits 8 2 0 k p x i flag neg (by decide) (by decide)
  have bound := unsignedDegree 8 2 0 k i p flag neg
  rw [eq] at bound
  have hsize : populationSize k p=k+e+l := by simp [p,populationSize]
  rw [hsize] at bound
  have hi : pair 8 2 k e l i flag neg 1 < size (pair 8 2 k e l i flag) := by
    unfold size;cases neg <;> omega
  have m := packLimit _ bound hi
  rw [digit,Kernel.unpackAt,Nat.div_eq_of_lt (m.trans_le (Nat.pow_le_pow_right (by omega) h)),Nat.zero_mod]

def shortThird (k e l s : ℕ) (i flag neg : Bool) :=
  if s ≤ k+e+l then
    let (X,Z) := Third.record 8 k neg e l i flag
    ((Z / (X^(k+e+l+1))^k) % X^(k+e+l+1)) / X^s % X
  else 0

theorem shortThirdEq (k e l s : ℕ) (i flag neg : Bool) :
    digit (pair 8 2 k e l i flag) neg s = shortThird k e l s i flag neg := by
  unfold shortThird
  split
  · next h =>
    rw [←jointRead 8 2 k k neg e l i flag (by decide) (by decide) le_rfl s h]
    have eq := Third.recordEq 8 k neg e l i flag
    have a : baseAt 8 2 k neg e l i flag = (Third.record 8 k neg e l i flag).1 := congrArg Prod.fst eq
    have d : storage 8 2 k neg e l i flag = (Third.record 8 k neg e l i flag).2 := congrArg Prod.snd eq
    simp only [readShort,a,d,Kernel.unpackAt]
  · exact absentDigit _ _ _ _ _ _ _ (by omega)

def shortFourth (k : ℕ) (i flag : Bool) (e l s : ℕ) :=
  let read := fun a => Kernel.fetch 16 8 e l k i true a k s
  if s ≤ k+e+l then (if flag then read 2 else read 0 + 2*read 1) else 0

theorem shortFourthEq (k : ℕ) (i flag : Bool) (e l : ℕ) (s : Fin 29) :
    library 28 8 3 k i e l flag s = shortFourth k i flag e l s.val := by
  rw [library,lastValue 8 16 k i flag (by decide),shortFourth]
  dsimp only
  split
  · rename_i hs
    have hg : s.val<populationSize k (lanes e l)+1 := by
      simp only [populationSize,lanes,Bool.false_eq_true,if_false,if_true];omega
    erw [channelMerge 8 16 k (lanes e l) i flag s.val hg]
    simp only [fun a => Kernel.fetchEq 16 8 e l k i true a k s.val le_rfl hs]
    <;> rfl
  rfl

def small (c : ℕ) : Library 28 := fun k i e l flag s =>
  if c=2 then shortThird k e l s.val i flag false - shortThird k e l s.val i flag true
  else if c=3 then shortFourth k i flag e l s.val else sliced c k i e l flag s

theorem smallEq (c : ℕ) : small c=sliced c := by
  funext k i e l flag s
  unfold small
  by_cases h : c=2
  · subst c
    rw [←slicedEq 8 2 (by decide) (by decide),if_pos rfl,library,valueAt,shortThirdEq,shortThirdEq]
  rw [if_neg h]
  split
  · next he =>
    subst c
    rw [←slicedEq 8 3 (by decide) (by decide),shortFourthEq]
  rfl
#print axioms smallEq
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
