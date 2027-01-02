import Uniform2754ChainPrefixProofShortRead
import Uniform2754ChainPrefixProofMatRow
import Uniform2754ChainPrefixProofShortBook
import Alias29ContactsPairGatherRead
import Uniform2754ChainRepairGapClipGrow
import Uniform2754ChainPrefixProofQuick
import Uniform2754ChainPrefixProofCommon
import Uniform2754ChainPrefixProofFetch
import Uniform2754ChainPrefixProofThird
import Uniform2754ChainPrefixProofDoubleFull
import Uniform2754ChainPrefixProofHeadSkip
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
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

open _root_.Alias29.Radix

theorem readPolyAll (N R j : ℕ) (f : ℕ → ℕ) (h : poly N 1 f < R) :
    unpack R (poly N R f) j = if j<N then f j else 0 := by
  split
  · exact polyExtract h (by assumption)
  rename_i hj
  have hr : 1 ≤ R := by omega
  rw [Kernel.unpackAt,Nat.div_eq_of_lt ((polyDigits N R f h).trans_le (Nat.pow_le_pow_right hr
    (show N ≤ j by omega))),Nat.zero_mod]

theorem positivePart (F : Bool → ℕ → ℕ) (G : ℕ → ℕ)
    (h : PackedTo n (F true)) (eq : ∀ r, F false r = F true r + poly (n+1) r G) (j : ℕ) :
    valueAt F j = if j≤n then G j else 0 := by
  obtain ⟨A,y⟩ := expandPack h
  have both (r : ℕ) : F false r = poly (n+1) r (fun x => A x+G x) := by
    rw [eq,y]
    simp only [poly,add_mul,sum_add_distrib]
  have x1 : poly (n+1) 1 A < size F := by rw [←y];unfold size;omega
  have x2 : poly (n+1) 1 (fun x => A x+G x) < size F := by rw [←both];unfold size;omega
  rw [valueAt,digit,digit,both,y,readPolyAll _ _ _ _ x2,readPolyAll _ _ _ _ x1]
  simp only [Nat.lt_succ_iff];split <;> omega

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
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





theorem finalOff (i : Fin 4) :
    shortOff b 3 t R i = offAmount b.val false t R i := by
  have h : i.val ≤ 3 := by omega
  simp only [shortOff,if_pos h,offAmount]
  congr 2
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have hj4 := (validAfter i j hj).2
  by_cases v : j=4
  · simp [feeJoin,v]
  simp [feeJoin,cutSpan,v,show j≤3 by omega]

theorem finalCenter : cutCenter b 3 t R = centerDigits b.val t R := by
  simp [cutCenter,cutSpan,centerDigits]

theorem finalGroup (hb : 2 ≤ b.val) (h : ∀ i, t i ≤ cap b.val+1) :
    groupedTerm b 3 u k p m t R = codeTerm u b.val k p m false t R := by
  rw [manualShort b 3 u k p m t R hb h (by intro j _;omega),
    manualEq u b.val k p false t R m h]
  have e (i : Fin 4) : ¬i.val < starts u b.val := by unfold starts;split_ifs <;> omega
  simp only [manual,manualTerm,asked,Paired.ask,perBand,bandRateAt,slotRate,if_neg (e _),
    finalOff,finalCenter]

theorem lastRank (a : Fin (radix b.val)) (x : Masks.Mask) :
    testShort b 3 a x = testRank b.val a x := by
  have h : (fun i : Fin 4 => decide (i.val ≤ 3) && x i) = x := by
    funext j
    simp [show j.val ≤ 3 by omega]
  rw [testShort,h]

theorem lastSigned (d : Mask) (hb : 2 ≤ b.val) :
    (signedTerm b 3 u k p m R d false : ℤ) - signedTerm b 3 u k p m R d true =
    integralCode u b.val k p m false (fixedMask 3 d) R * (if m.Nonempty then 1 else 4) := by
  simp only [signedTerm,integralCode,Nat.cast_sum,sum_mul,←sum_sub_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
  rw [lastRank,finalGroup b u k p m _ R hb (testBound _ _ _)]
  have sub (v : ℤ) : (sideWeight false v : ℤ) - sideWeight true v = v := by
    simp only [sideWeight,if_true,Bool.false_eq_true,if_false]
    omega
  simp only [Nat.cast_mul,←sub_mul,sub]
  split <;> norm_num <;> ring


variable (i flag : Bool)
def lastEval :=
  ∑ d : Mask, if byFlag i d = flag ∧ fits 3 d then
    natCode u b.val k p (needMask i d) false (fixedMask 3 d) R *
      (if (needMask i d).Nonempty then 1 else 4)
    else 0

theorem lastAdd (hb : 2 ≤ b.val) :
    unsigned b 3 u k i p flag false R =
    unsigned b 3 u k i p flag true R + lastEval b u k p R i flag := by
  rw [unfoldSide,unfoldSide,lastEval,←sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  split
  · let m := needMask i d
    have a := lastSigned b u k p m R d hb
    have eq : integralCode u b.val k p m false (fixedMask 3 d) R =
        (natCode u b.val k p m false (fixedMask 3 d) R : ℤ) := by
      have h := (panelInt u b.val k p m false (fixedMask 3 d) R).trans
        (natEq u b.val k p m false (fixedMask 3 d) R).symm
      exact_mod_cast h
    rw [eq,sub_eq_iff_eq_add'] at a
    exact_mod_cast a
  simp

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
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

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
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







def sliced (c : ℕ) : Library 28 := fun k i e l flag s =>
  if k+e+l≤28 then
    match c with
    | 0 => if i=flag ∧ l=0 then headRate k e i s.val else 0
    | 1 => if l=0 then secondRate k false e i flag s.val - secondRate k true e i flag s.val else 0
    | 2 => Third.grab k e l s.val i flag false - Third.grab k e l s.val i flag true
    | _ => fourth k i flag e l s.val
  else library 28 8 c k i e l flag s

theorem slicedEq (hb : 8 ≤ b.val) (hc : c<4) : library 28 b c = sliced c := by
  funext k i e l flag s
  unfold sliced
  split
  · rename_i h
    interval_cases c
    · exact priceAtHead k hb e l h i flag s
    · exact priceAtSecond k e l i flag hb h s
    · rw [packedLibraryEq 28 hb (by decide : 2<4)]
      simp only [packedLibrary,if_pos h,Third.grabEq k false e l (by omega),
        Third.grabEq k true e l (by omega)]
    · exact priceAtLast b k i flag hb e l h s
  have a : pair b c k e l i flag = pair 8 c k e l i flag := by
    funext q r
    exact sharedBits hb c k _ r i flag q
  simp only [library,a]

end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
