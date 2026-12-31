import Uniform2752ProductTail
import Uniform2754ChainBinsPlane0
import Uniform2754ChainBinsPlane1
import Uniform2754ChainBinsPlane2
import Uniform2754ChainBinsPlane3
import Uniform2754ChainBinsPlane4
import Uniform2754ChainBinsPlane5

namespace Uniform2752ProductBanks
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
section Fee
open Uniform2754.ChainDetailed.Product.CellCommon

def address (k t r : Nat) :=
  if k = 0 then t else if k < 4 then
    5 + ((k-1)*5+t)*49+r
  else 740+(k-4)*49+r

def value (q a : Nat) :=
  if a < 5 then computeGuardFee q 0 a 0
  else if a < 740 then
    let b := a-5
    computeGuardFee q (b/245+1) (b/49%5) (b%49)
  else computeGuardFee q ((a-740)/49+4) 0 ((a-740)%49)

theorem value_eq (q k t r : Nat) (ht : t < 5) (hr : r < 49) :
    value q (address k t r) = computeGuardFee q k t r := by
  by_cases h0 : k = 0
  · subst k
    simp [address, value, ht, computeGuardFee]
  by_cases h4 : k < 4
  · let x := ((k-1)*5+t)*49+r
    have a : address k t r = 5+x := by simp only [address, if_neg h0, if_pos h4, x]
    rw [a]
    unfold value
    rw [if_neg (by omega : ¬ 5+x < 5), if_pos (by unfold x; omega : 5+x < 740)]
    dsimp only
    congr 1 <;> unfold x <;> omega
  · let x := (k-4)*49+r
    have a : address k t r = 740+x := by simp only [address, if_neg h0, if_neg h4, x]
    rw [a]
    unfold value
    rw [if_neg (by omega : ¬ 740+x < 5), if_neg (by omega : ¬ 740+x < 740)]
    have hk : (740+x-740)/49+4 = k := by unfold x; omega
    have he : (740+x-740)%49 = r := by unfold x; omega
    rw [hk, he]
    obtain ⟨n, hn⟩ : ∃ n : Nat, k = n+4 := ⟨k-4,by omega⟩
    subst k
    rfl

def vector (q : Nat) := ((List.range 985).map (value q)).toArray

def expand (q : Nat) (A : Array Nat) (idx : Nat) :=
  if idx ≥ (min q 8 + 1) * 245 then 0
  else A[address (idx/49/5) (idx/49%5) (idx%49)]?.getD 0

theorem expand_eq (q : Nat) : expand q (vector q) = guardFeeLeaf q := by
  funext idx
  unfold expand guardFeeLeaf
  split
  · rfl
  · have ha : address (idx/49/5) (idx/49%5) (idx%49) < 985 := by
      unfold address
      split_ifs <;> omega
    simp only [vector, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_range ha, Option.map_some, Option.getD_some]
    exact value_eq q _ _ _ (by omega) (by omega)

theorem bank_eq (q : Nat) :
    NatBank.build (expand q (vector q)) 12 0 1 = buildGuardFeeBank q := by
  unfold buildGuardFeeBank
  rw [expand_eq]

#print axioms value_eq
#print axioms expand_eq
#print axioms bank_eq

end Fee

open Uniform2754.ChainDetailed.Product Uniform2754.Small.Packed
open Short2755.Primary.RootGame.Alias29 Reentry.ChainBins.Spill

def keys (L : Nat) (p : Dense.Plane) :=
  let codes := (List.range L).flatMap fun x =>
    (List.range L).flatMap fun y =>
      (List.range (L*L)).filterMap fun i =>
        let c := Dense.slot (p x y) i
        if c = 0 then none else some (c % 2^72)
  ((codes.mergeSort (fun a b => decide (a ≤ b))).eraseReps).toArray

def tree (A : Array Nat) : Nat → Nat → KeyTree
  | 0, i =>
    let c := A[i]?.getD 0
    .leaf (Profile.part c 0) (Profile.part c 1) (Profile.part c 2) (Profile.part c 3)
  | d+1, i =>
    let j := i + 2^d
    .node (A[j]?.getD (2^72)) (tree A d i) (tree A d j)

def sums (L : Nat) (p : Dense.Plane) (d : Nat) (K : KeyTree) : Nat → Nat → Int :=
  let C := collapsePlane d K L p
  if KeyTree.wf d K && C.1 then
    fun k =>
      let T := scaleTreeCenter k d K C.2
      fun m => IntTree.eval (polyEntrant768 m) d K T
  else fun k m => evalPlane768 L k m p

theorem sums_eq (L : Nat) (p : Dense.Plane) (d : Nat) (K : KeyTree) (k m : Nat) :
    sums L p d K k m = evalPlane768 L k m p := by
  unfold sums
  dsimp only
  split
  · rename_i h
    obtain ⟨ht,hc⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hw,ev⟩ := collapsePlane_eval ht L p hc
    exact (scaleTreeCenter_eval k m d K ht _ hw).trans (ev k m)
  · rfl

def generate (s : Nat) (p : Dense.Plane) :=
  let L := Dense.side s
  let A := keys L p
  let d := Nat.log2 (2*A.size-1)
  let read := sums L p d (tree A d 0)
  fun k m =>
    let z := (read k m).toNat
    fun i => _root_.Alias29.Radix.unpack R768 z i

theorem generate_eq (s : Nat) (p : Dense.Plane) (ok : checkedPlane s p = true)
    (k m i : Nat) (hk : k+m ≤ 28) (hi : i ≤ k+m) :
    generate s p k m i = template s k m i := by
  have eq : evalPlane768 (Dense.side s) k m p =
      (_root_.Alias29.Radix.encode R768 (k+m+1) (template s k m) : Int) := by
    rw [← plane_eq768 ok k m, ← histSigned (rowWidth s) (rowBlock s) k m (R768 : Int)]
    unfold _root_.Alias29.Radix.encode template
    push_cast <;> rfl
  simp only [generate, sums_eq, eq, Int.toNat_natCast]
  exact _root_.Alias29.Radix.extract R768 (by unfold R768; positivity) (k+m+1)
    (template s k m) (fun j _ => templateBound28 s k m j hk) i (by omega)

def plane : Nat → Dense.Plane
  | 0 => Dense.S0.data
  | 1 => Dense.S1.data
  | 2 => Dense.S2.data
  | 3 => Dense.S3.data
  | 4 => Dense.S4.data
  | _ => Dense.S5.data

def low : Low := fun s => generate s (plane s)

theorem low_ok (s : Nat) (hs : s < 6) (k m : Nat) (hk : k+m ≤ 28)
    (i : Nat) (hi : i ≤ k+m) :
    template s k m i ≤ low s k m i := by
  have hp : checkedPlane s (plane s) = true := by
    interval_cases s
    · exact plane0
    · exact plane1
    · exact plane2
    · exact plane3
    · exact plane4
    · exact plane5
  exact (generate_eq s (plane s) hp k m i hk hi).symm.le

#print axioms sums_eq
#print axioms generate_eq
#print axioms low_ok

end Uniform2752ProductBanks
