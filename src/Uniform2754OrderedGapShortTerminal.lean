import Alias29ContactsPairRankLiteEq
import Uniform2754OrderedGapDiagonal
import Uniform2754OrderedGapShortLite
import Uniform2754OrderedGapShortSigned
import Uniform2754OrderedGapSweep

-- Uniform2754OrderedGapClipped
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000

variable (b : Fin 11) (c : ℕ) (s : CDF.Quad)

theorem clipped_exit (i j : ℕ) (h : c < j) (hj : j < 4) :
    exitSpan b.val (clipped b c s) i j =
      2^(3-j+i) * spanCount b.val (clipped b c s) i 4 := by
  have r : readily b.val (clipped b c s) j := by
    interval_cases j <;> norm_num [readily,clipped] at * <;> split_ifs <;> omega
  have e : Paired.selected b.val (clipped b c s) i j =
      Paired.selected b.val (clipped b c s) i 4 := by
    funext p
    unfold Paired.selected clipped
    split_ifs <;> first | rfl | omega
  rw [exitSpan,if_pos r,spanCount,e]
  rfl

theorem clipped_center (hc : c < 4) :
    cutCenter b c (clipped b c s) 1 = centerDigits b.val (clipped b c s) 1 := by
  interval_cases c <;>
    simp (disch := decide) [cutCenter,cutSpan,centerDigits,closeSpan,clipped_exit] <;> ring

private theorem tail_eq (i c : ℕ) (hc : c < 4) (hi : i ≤ c)
    (e : ℕ → ℕ) (v : ℕ) (he : ∀ j, c < j → j < 4 → e j = 2^(3-j+(i+1))*v) :
    let a := match i with
      | 0 => [1,2,3,4]
      | 1 => [2,3,4]
      | 2 => [3,4]
      | _ => [4]
    (a.map (fun j => if j=4 then 2^(i+1)*v*(2^(3-c)*1)
      else if j≤c then e j else 0)).sum =
      (a.map (fun j => if j=4 then 2^(i+1)*v*1 else e j)).sum := by
  interval_cases c <;> interval_cases i <;>
    simp (disch := decide) [he] <;> ring

theorem clipped_slot (hc : c < 4) (i : Fin 4) :
    shortOff b c (clipped b c s) 1 i =
      if i.val ≤ c then offAmount b.val false (clipped b c s) 1 i else 0 := by
  by_cases h : i.val ≤ c
  · rw [shortOff,if_pos h,if_pos h,offAmount]
    congr 2
    exact tail_eq i.val c hc h (exitSpan b.val (clipped b c s) (i.val+1))
      (spanCount b.val (clipped b c s) (i.val+1) 4)
      (clipped_exit b c s (i.val+1))
  simp [shortOff,h]
#print axioms clipped_center
#print axioms clipped_slot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending

-- Uniform2754OrderedGapShortOffers
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 15000
variable (b : Fin 11) (c : ℕ) (s : CDF.Quad) (hc : c < 4)
include hc

theorem center_lite :
    cutCenter b c (clipped b c s) 1 = PairLite.Short.start b.val c (s 0) (s 1) (s 2) (s 3) := by
  rw [clipped_center b c s hc,RapidRank.centerEq]
  simp only [PairLite.Short.start,PairLite.center,cntFast]
  rfl

theorem slot_lite0 :
    shortOff b c (clipped b c s) 1 0 = PairLite.Short.slot0 b.val c (s 0) (s 1) (s 2) (s 3) := by
  rw [clipped_slot b c s hc,RapidRank.offerEq0]
  simp only [PairLite.Short.slot0,PairLite.offer0,cntFast]
  rfl

theorem slot_lite1 :
    shortOff b c (clipped b c s) 1 1 = PairLite.Short.slot1 b.val c (s 0) (s 1) (s 2) (s 3) := by
  rw [clipped_slot b c s hc,RapidRank.offerEq1]
  simp only [PairLite.Short.slot1,PairLite.offer1,cntFast]
  rfl

theorem slot_lite2 :
    shortOff b c (clipped b c s) 1 2 = PairLite.Short.slot2 b.val c (s 2) (s 3) := by
  rw [clipped_slot b c s hc,RapidRank.offerEq2]
  simp only [PairLite.Short.slot2,PairLite.offer2,cntFast]
  rfl

theorem slot_lite3 :
    shortOff b c (clipped b c s) 1 3 = PairLite.Short.slot3 b.val c (s 2) (s 3) := by
  rw [clipped_slot b c s hc,RapidRank.offerEq3]
  simp only [PairLite.Short.slot3,PairLite.offer3,cntFast]
  rfl

theorem compact_lite (u k x y : ℕ) (m : Masks.Mask) :
    compact b c u k (counts x y) (clipped b c s) 1 m =
      PairLite.fall y (PairLite.roleCount m true) * PairLite.fall x (PairLite.roleCount m false) *
      (PairLite.Short.start b.val c (s 0) (s 1) (s 2) (s 3)^k *
        (PairLite.Short.high u b.val c (s 2) (s 3)^(y-PairLite.roleCount m true) *
         PairLite.Short.low u b.val c (s 0) (s 1) (s 2) (s 3)^(x-PairLite.roleCount m false))) *
      PairLite.Short.price u b.val c m (s 0) (s 1) (s 2) (s 3) := by
  simp only [compact,available,fromSlot,required,counts,if_true,Bool.false_eq_true,if_false,
    center_lite b c s hc,slot_lite0 b c s hc,slot_lite1 b c s hc,slot_lite2 b c s hc,slot_lite3 b c s hc,
    RapidRank.fallLite,PairLite.Short.high,PairLite.Short.low,PairLite.Short.price,PairLite.factorAt,
    PairLite.reserve,decide_eq_true_eq]
  rfl
#print axioms compact_lite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending

-- Uniform2754OrderedGapShortSweep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 15000

variable (b : Fin 11) (c u k x y : ℕ) (m d : Mask)

theorem term_diff (hc : c < 4) :
    compactTotal b c u k (counts x y) m 1 d =
      (if m.Nonempty then 1 else 4 : ℤ) *
      PairLite.Oriented.diff (PairLite.Short.cell u b.val c (masksEquiv m)
        (masksEquiv (fixedMask c d)) k x y) := by
  let h := PairLite.roleCount (masksEquiv m) true
  let l := PairLite.roleCount (masksEquiv m) false
  let r := PairLite.fall y h * PairLite.fall x l
  let v := PairLite.Short.value u b.val c (masksEquiv m) k (x-l)
  let g := fun z w => PairLite.Short.high u b.val c z w ^ (y-h)
  let e := masksEquiv (fixedMask c d)
  have scaled :
      PairLite.Oriented.diff (PairLite.Short.cell u b.val c (masksEquiv m) e k x y) =
      r * PairLite.Oriented.diff (PairLite.Oriented.sweep b.val e v g) := by
    change PairLite.Oriented.diff (fun p => if r=0 then 0 else
      r * PairLite.Oriented.sweep b.val e v g p) = _
    by_cases hr : r=0 <;> simp [PairLite.Oriented.diff,hr,mul_sub]
  rw [scaled,Suffix.sweep_eq,compactTotal,←RapidRank.totalLite,Suffix.transpose]
  simp only [Suffix.plane_eq,mul_sum,sum_mul]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ =>
    sum_congr rfl fun a _ => sum_congr rfl fun t _ => ?_
  let s : CDF.Quad := ![a,t,z,w]
  have sign : orientInt (fixedMask c d) (markSlot b.val s) = PairLite.calcOrient b.val e a t z w := by
    rw [signProductEq];rfl
  have cost := compact_lite b c s hc u k x y (masksEquiv m)
  change (FastEnd.fastMass b.val a t z w:ℤ) * compactEntry b c u k (counts x y) m 1 d s
    (markSlot b.val s) = _
  rw [compactEntry,sign,cost]
  have a0 : s 0 = a := rfl
  have a1 : s 1 = t := rfl
  have a2 : s 2 = z := rfl
  have a3 : s 3 = w := rfl
  by_cases hm : FastEnd.fastMass b.val a t z w=0
  · simp [v,PairLite.Short.value,hm]
  simp only [a0,a1,a2,a3,v,g,r,h,l,PairLite.Short.value,if_neg hm,
    Nat.mul_eq,Nat.pow_eq,Nat.cast_mul]
  ring

#print axioms term_diff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending

-- Uniform2754OrderedGapShortTerminal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset Batch Prefix.Mixed Prefix.Mixed.Ending _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
variable (b : Fin 11) (c u k x y : ℕ) (i : Bool)

def sidePart (m d : Mask) (p : Bool) :=
  if fits c d then (if m.Nonempty then 1 else 4) *
    PairLite.Short.cell u b.val c (masksEquiv m) (masksEquiv (fixedMask c d)) k x y p else 0

theorem side_part (hc : c < 4) (p : Bool) :
    (∑ d : Mask, sidePart b c u k x y (needMask i d) d p) =
    PairLite.Short.side u b.val c k x y i p := by
  let F := fun m d : Mask => sidePart b c u k x y m d p
  trans ∑ d : Mask, if pending d=false then F (needMask i d) d else 0
  · apply sum_congr rfl
    intro d _
    split
    · rfl
    rename_i he
    have bad : ¬fits c d := by
      intro h
      have hd : (3:Fin 4) ∈ d := by simpa [pending] using he
      have e : 3<c := h _ hd
      omega
    simp [sidePart,bad]
  rw [splitPending]
  have clip (d : Mask) : masksEquiv (fixedMask c d) = PairLite.Short.fixed c (masksEquiv d) := by
    funext j;simp [PairLite.Short.fixed,masksEquiv,fixedMask]
  have fit (d : Mask) : fits c d ↔ PairLite.Short.fits c (masksEquiv d) = true := by
    simp [PairLite.Short.fits,masksEquiv,fits,Fin.forall_fin_succ,or_iff_not_imp_left,and_assoc]
  have bits (j r v q : Bool) : PairLite.Oriented.bits j r v q = ![j,r,v,q] := by
    funext t;fin_cases t <;> rfl
  have hit (j r v q : Bool) : (fromBits ![j,r,v,q]).Nonempty ↔ (j || r || v || q) = true := by
    simp [fromBits,masksEquiv,Finset.Nonempty,Fin.exists_fin_succ,or_assoc]
  rw [PairLite.Short.side,show PairLite.Oriented.eight = trio by rfl]
  apply congrArg trio
  funext j r v
  simp only [F,sidePart,clip,fit,bits,hit]
  simp only [fromBits,Equiv.apply_symm_apply]

theorem terminal_read (hc : c < 4) :
    (shortTableInt u b c k i x y).toNat = PairLite.Short.total u b.val c k x y i := by
  have bridge : shortTableInt u b c k i x y =
      (PairLite.Short.side u b.val c k x y i false : ℤ) -
        PairLite.Short.side u b.val c k x y i true := by
    rw [←side_part b c u k x y i hc,←side_part b c u k x y i hc]
    simp only [shortTableInt,Nat.cast_sum,←sum_sub_distrib,sidePart]
    refine sum_congr rfl fun d _ => ?_
    by_cases h : fits c d
    · simp only [if_pos h,term_diff b c u k x y _ _ hc,PairLite.Oriented.diff,Nat.cast_mul,
        Nat.cast_ite,Nat.cast_one,Nat.cast_ofNat,mul_sub]
    simp [h]
  rw [bridge,Int.toNat_sub]
  rfl

theorem terminal_lite_bound (hc : c < 4) (n : ℕ) {p t r : ℕ}
    (guard : Forward.folded (fun x y => (PairLite.Short.total u b.val c k x y i:ℤ)) p t * 2^61 ≤
      r * 32^p * 16^t * denominator b.val (k+p+t)) :
    shortKernel u n b c k i p t ≤ _root_.Uniform2754.Small.Packed.Columns.Directed.raw p t r := by
  have pos : 0 < radix b.val := (limits b.val).1
  unfold shortKernel
  refine Forward.normalized (by unfold denominator;positivity) ?_ guard
  intro j hj
  rw [Int.toNat_natCast,←terminal_read b c u k j (p-j+t) i hc]
  apply Forward.clipped
  rw [short_table,show k+j+(p-j+t)=k+p+t by omega]
#print axioms terminal_lite_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
