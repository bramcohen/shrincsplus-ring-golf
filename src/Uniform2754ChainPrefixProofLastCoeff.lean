import Uniform2754ChainPrefixProofCommon
import Uniform2754ChainPrefixProofLastSame
import Uniform2754ChainPrefixProofPolyAdd
import Uniform2754ChainPrefixProofFetch
import Uniform2754ChainPrefixProofQuick
import Alias29ContactsPairGatherRead
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

open _root_.Alias29 RapidRank
variable (T L : ℕ) (d : Mask) (neg : Bool)






variable (i flag : Bool)
def lastCoeff (s : ℕ) :=
  ∑ d : Mask, if byFlag i d = flag ∧ fits 3 d then
    unitCoeff u b.val k p (needMask i d) false (fixedMask 3 d) s *
      (if (needMask i d).Nonempty then 1 else 4)
    else 0

theorem lastPoly :
    poly (populationSize k p+1) R (lastCoeff b u k p i flag) =
      lastEval b u k p R i flag := by
  unfold poly lastCoeff
  simp only [sum_mul]
  rw [sum_comm]
  unfold lastEval
  refine sum_congr rfl fun d _ => ?_
  by_cases h : byFlag i d = flag ∧ fits 3 d
  · simp only [if_pos h,←polyUnit,poly,sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_right_comm]
  simp [h]

theorem lastValue (hb : 2≤b.val) (e l : ℕ) (j : ℕ) :
    valueAt (pair b 3 k e l i flag) j = if j≤k+e+l then
        lastCoeff b u k (fun a => if a then l else e) i flag j else 0 := by
  let r := fun a : Bool => if a then l else e
  have eq (q : Bool) : pair b 3 k e l i flag q = unsigned b 3 u k i r flag q := by
    funext x
    exact (sumBits b 3 u k r x i flag q hb (by decide)).symm
  have deg : PackedTo (populationSize k r) (pair b 3 k e l i flag true) := by
    rw [eq];exact unsignedDegree .. 
  refine positivePart (pair b 3 k e l i flag) (lastCoeff b u k r i flag) deg ?_ j
  intro x
  rw [eq,eq,lastPoly]
  exact lastAdd b u k r x i flag hb

theorem switchLast (F : Mask → Mask → ℕ) :
    (∑ d : Mask, if fits 3 d then F (needMask i d) (fixedMask 3 d) else 0) =
    ∑ d : Mask, if pending d=true then F (needMask i d) d else 0 := by
  have e (d : Mask) : fits 3 d ↔ pending d=false := by
    simp [fits,pending,Fin.forall_fin_succ]
  have w (a x r : Bool) :
      fixedMask 3 (fromBits ![a,x,r,false]) = fromBits ![a,x,r,true] := by
    ext j
    fin_cases j <;> simp [fixedMask,fromBits,masksEquiv]
  simp_rw [e]
  trans ∑ d : Mask, if pending d=false then
    (fun m v => F m (fixedMask 3 v)) (needMask i d) d else 0
  · rfl
  rw [splitPending i false (fun m v => F m (fixedMask 3 v)),splitPending i true F]
  simp only [w]

theorem lastSum (s : ℕ) :
    lastCoeff b u k p i flag s =
      ∑ d : Mask, if pending d=true then
      (if decide (needMask i d ≠ ∅) = flag then
        unitCoeff u b.val k p (needMask i d) false d s *
        (if (needMask i d).Nonempty then 1 else 4) else 0) else 0 := by
  let F := fun m d => if decide (m ≠ ∅) = flag then unitCoeff u b.val k p m false d s *
    (if m.Nonempty then 1 else 4) else 0
  rw [←switchLast i F]
  simp only [lastCoeff,F,byFlag]
  apply sum_congr rfl
  intro d _
  by_cases q : fits 3 d <;> simp [q]

theorem channelMerge (s : ℕ) (h : s<populationSize k p+1) :
    lastCoeff b u k p i flag s =
    if flag then Kernel.channel u b.val k p i true s 2
    else Kernel.channel u b.val k p i true s 0 + 2*Kernel.channel u b.val k p i true s 1 := by
  rw [lastSum]
  cases flag
  · simp only [Bool.false_eq_true,if_false,Kernel.channel,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    have sm := thinSmaller u b.val k p (needMask i d) d s h
    by_cases z : (needMask i d).Nonempty
    · simp [Kernel.lineItem,z,z.ne_empty]
    · have h0 := not_nonempty_iff_eq_empty.mp z
      by_cases hd : pending d=true
      · simp [Kernel.lineItem,hd,h0] at sm ⊢
        omega
      simp [hd]
  simp only [if_true,Kernel.channel]
  apply sum_congr rfl
  intro d _
  by_cases z : (needMask i d).Nonempty
  · simp [Kernel.lineItem,z,z.ne_empty]
  simp [Kernel.lineItem,not_nonempty_iff_eq_empty.mp z]


def fourth (e l s : ℕ) :=
  let read := fun a => Kernel.fetch 16 8 e l (28-(e+l)) i true a k s
  if s ≤ k+e+l then (if flag then read 2 else read 0 + 2*read 1) else 0

theorem priceAtLast (hb : 8 ≤ b.val) (e l : ℕ) (h : k+e+l ≤ 28) (s : Fin 29) :
    library 28 b 3 k i e l flag s = fourth k i flag e l s.val := by
  have eq : pair b 3 k e l i flag = pair 8 3 k e l i flag := by
    funext q r
    exact sharedBits hb 3 k _ r i flag q
  rw [library,eq,lastValue 8 16 k i flag (by decide),fourth]
  dsimp only
  split
  · rename_i hs
    have hg : s.val<populationSize k (lanes e l)+1 := by
      simp only [populationSize,lanes,Bool.false_eq_true,if_false,if_true];omega
    erw [channelMerge 8 16 k (lanes e l) i flag s.val hg]
    simp only [fun a => Kernel.fetchEq 16 8 e l (28-(e+l)) i true a k s.val (by omega) hs]
    <;> rfl
  rfl

#print axioms priceAtLast
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

