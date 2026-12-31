import Uniform2752ProductSupport
import Uniform2752ProductBasis

namespace Uniform2752ProductEdges
open Uniform2754.ChainDetailed.Product Uniform2754.ChainCompact
open Uniform2754.ChainDetailed.Product.RankCert Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2752ProductSupport
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

def fromBasis (outR k targetM : Nat)
    (basis : List (List PolyAB) × List (List PolyAB)) : Option (List (Nat × List Nat)) :=
  let totBases := basis.1
  let shfBases := basis.2
  let kIdx := k
  let b0t := getBasisPoly totBases 0 kIdx
  let b1t := getBasisPoly totBases 1 kIdx
  let b2t := getBasisPoly totBases 2 kIdx
  let b3t := getBasisPoly totBases 3 kIdx
  let b4t := getBasisPoly totBases 4 kIdx
  let b0s := getBasisPoly shfBases 0 kIdx
  let b1s := getBasisPoly shfBases 1 kIdx
  let b2s := getBasisPoly shfBases 2 kIdx
  let b3s := getBasisPoly shfBases 3 kIdx
  let b4s := getBasisPoly shfBases 4 kIdx
  let optRows : Option (List (ℕ × List ℕ)) :=
    if outR == 0 then
      pairPrefs k targetM b0t b0s
    else if outR == 1 then
      pairPrefs k targetM
        (combineRolePoly 1 b0t b1t b2t b3t b4t)
        (combineRolePoly 1 b0s b1s b2s b3s b4s)
    else
      match pairPrefs k targetM (combineRolePoly 2 b0t b1t b2t b3t b4t)
              (combineRolePoly 2 b0s b1s b2s b3s b4s),
            pairPrefs k targetM (combineRolePoly 3 b0t b1t b2t b3t b4t)
              (combineRolePoly 3 b0s b1s b2s b3s b4s),
            pairPrefs k targetM (combineRolePoly 4 b0t b1t b2t b3t b4t)
              (combineRolePoly 4 b0s b1s b2s b3s b4s),
            pairPrefs k targetM (combineRolePoly 5 b0t b1t b2t b3t b4t)
              (combineRolePoly 5 b0s b1s b2s b3s b4s) with
      | some r2, some r3, some r4, some r5 =>
          some (mergeMaxPref (mergeMaxPref r2 r3) (mergeMaxPref r4 r5))
      | _, _, _, _ => none
  optRows

def prefs (sh outR k targetM : Nat) :=
  fromBasis outR k targetM (accumCorners sh targetM 0 (8-targetM))

def makeEdge (sh k m : Nat) (p : Nat × List Nat) : CompactEdge :=
  let a := p.1 >>> 4
  let b := p.1 &&& 15
  let sp := sigmaSplitSpec sh (k+m-a-b)
  let N := shapeRadix sh
  let D := 2048*N*(16*N)^k*(32768*N)^m*sp.2
  let top := fun c => ceilDiv (c <<< 60) D
  let c0 := slotWeightAt m p.2 sp 0
  let step := fun (st : Nat × List (Nat × Nat)) (i : Nat) =>
    let c := st.1 + slotWeightAt m p.2 sp (i+1)
    let w := top c - top st.1
    (c, if w = 0 then st.2 else (i,w)::st.2)
  let a20 := (List.range 20).foldl step (c0,[])
  ⟨a,b,top a20.1,top c0,a20.2.reverse⟩

theorem prefix_pay (D c prev paid : Nat) (hd : 0 < D)
    (ok : ceilDiv (prev <<< 60) D ≤ paid) :
    (prev+c) <<< 60 ≤ D * (paid +
      (ceilDiv ((prev+c) <<< 60) D - ceilDiv (prev <<< 60) D)) := by
  have base : ceilDiv ((prev+c) <<< 60) D ≤ paid +
      (ceilDiv ((prev+c) <<< 60) D - ceilDiv (prev <<< 60) D) := by omega
  rw [Nat.mul_comm D]
  exact (Uniform2754.Small.Packed.ceil_bound _ _ hd).trans (Nat.mul_le_mul_right _ base)

def group (sh role k m : Nat) :=
  (((prefs sh role k m).getD []).map (makeEdge sh k m)).filter
    fun e => decide (e.a + e.b ≤ k+m)

theorem group_exit (sh role k m : Nat) (e : CompactEdge)
    (he : e ∈ group sh role k m) : e.a+e.b ≤ k+m := by
  exact of_decide_eq_true (List.mem_filter.mp he).2

def leaf (idx : Nat) :=
  if idx < 675 then group (shapeFromCompactIdx5 (idx/135)) (idx/45%3) (idx/5%9) (idx%5)
  else []

def bank := EdgeBank.build leaf 10 0 1

theorem read_bank (f : Nat → List CompactEdge) (d base stride i : Nat)
    (h : i < 2^d) :
    (EdgeBank.build f d base stride).get i = f (base+i*stride) := by
  induction d generalizing base stride i with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    simp [EdgeBank.build, EdgeBank.get]
  | succ d ih =>
    rw [pow_succ] at h
    have half : i/2 < 2^d := by omega
    rw [EdgeBank.build, EdgeBank.get]
    split
    · rw [ih _ _ _ half]
      have hi : 2*(i/2) = i := by omega
      have ha : base+i/2*(2*stride) = base+i*stride :=
        calc
          _ = base+2*(i/2)*stride := by ring
          _ = _ := by rw [hi]
      rw [ha]
    · rw [ih _ _ _ half]
      have hi : 2*(i/2)+1 = i := by omega
      have ha : base+stride+i/2*(2*stride) = base+i*stride :=
        calc
          _ = base+(2*(i/2)+1)*stride := by ring
          _ = _ := by rw [hi]
      rw [ha]

theorem edge_exit (sh role k m : Nat) (hr : role < 3) (hk : k ≤ 8)
    (hm : m ≤ 4) (e : CompactEdge) (he : e ∈ bank.get (groupIdx sh role k m)) :
    e.a+e.b ≤ k+m := by
  have small : shapeCompactIdx5 sh < 5 := by
    unfold shapeCompactIdx5
    split_ifs <;> decide
  have lim : groupIdx sh role k m < 675 := by unfold groupIdx; omega
  have hc : groupIdx sh role k m / 5 % 9 = k := by unfold groupIdx; omega
  have hm' : groupIdx sh role k m % 5 = m := by unfold groupIdx; omega
  unfold bank at he
  rw [read_bank leaf 10 0 1 (groupIdx sh role k m) (by omega), Nat.mul_one, Nat.zero_add, leaf, if_pos lim,
    hc, hm'] at he
  exact group_exit _ _ k m e he

theorem next_supported (q j : Nat) (s : Mix.State) (t l w sh role : Nat)
    (parent : Supported q j s) (step : j < 11)
    (fresh : l ≤ s.h) (cap : s.k+s.x+s.y+s.h+t ≤ min q 9)
    (live : s.k+t+l ≤ 8) (small : t+l ≤ 4)
    (hw : endpoint q j s t l w) (hr : role < 3)
    (e : CompactEdge) (he : e ∈ bank.get (groupIdx sh role s.k (t+l))) :
    Supported q (j+1) (nextStateKXY s.k s.x s.y (t+l) w e) := by
  have hex := edge_exit sh role s.k (t+l) hr (by omega) small e he
  have hs := projected q j s t l e.a e.b w parent step fresh cap live (by omega) hw
  simpa only [nextStateKXY, child, Nat.add_assoc] using hs

def limit (B : EdgeBank) (i : Nat) :=
  (B.get i).filter fun e => decide (e.a+e.b ≤ i/5%9 + i%5)

def checked (B : EdgeBank) := EdgeBank.build (limit B) 10 0 1

theorem exit_ok (B : EdgeBank) (sh role k m : Nat)
    (hr : role < 3) (hk : k ≤ 8) (hm : m ≤ 4)
    (e : CompactEdge) (he : e ∈ (checked B).get (groupIdx sh role k m)) :
    e.a+e.b ≤ k+m := by
  have small : shapeCompactIdx5 sh < 5 := by
    unfold shapeCompactIdx5
    split_ifs <;> decide
  have lim : groupIdx sh role k m < 675 := by unfold groupIdx; omega
  have hc : groupIdx sh role k m / 5 % 9 = k := by unfold groupIdx; omega
  have hm' : groupIdx sh role k m % 5 = m := by unfold groupIdx; omega
  unfold checked at he
  rw [read_bank (limit B) 10 0 1 (groupIdx sh role k m) (by omega), Nat.mul_one, Nat.zero_add, limit, hc, hm'] at he
  exact of_decide_eq_true (List.mem_filter.mp he).2

theorem edge_ok (B : EdgeBank) (q j : Nat) (s : Mix.State) (t l w sh role : Nat)
    (parent : Supported q j s) (step : j < 11)
    (fresh : l ≤ s.h) (cap : s.k+s.x+s.y+s.h+t ≤ min q 9)
    (live : s.k+t+l ≤ 8) (small : t+l ≤ 4)
    (hw : endpoint q j s t l w) (hr : role < 3)
    (e : CompactEdge) (he : e ∈ (checked B).get (groupIdx sh role s.k (t+l))) :
    Supported q (j+1) (nextStateKXY s.k s.x s.y (t+l) w e) := by
  have hex := exit_ok B sh role s.k (t+l) hr (by omega) small e he
  have hs := projected q j s t l e.a e.b w parent step fresh cap live (by omega) hw
  simpa only [nextStateKXY, child, Nat.add_assoc] using hs

#print axioms exit_ok
#print axioms edge_ok
#print axioms prefix_pay
#print axioms group_exit
#print axioms read_bank
#print axioms edge_exit
#print axioms next_supported

end Uniform2752ProductEdges
