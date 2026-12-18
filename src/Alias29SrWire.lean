import Alias29SrContext
import Alias29ColumnRoot
namespace Alias29.Shortage
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 750000

theorem hiBitNat (x : FieldTree.Node) : nodeHiBit x = x.toNat / 2^128 := by
  have b := x.isLt
  rw [nodeHiBit,BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  split <;> omega

theorem firstTag {x : Site} (ok : x.ok) : BitVec.ofNat 64 x.tag =
    packHdr0 TAG_CIRCUIT KIND_H_HT 3 x.i (x.k-1) x.n (hiMaskOf [x.a,x.b]) := by
  have l := x.a.isLt
  have r := x.b.isLt
  unfold Site.ok at ok
  rw [packHdr0,hiMaskOf_pair,hiBitNat,hiBitNat]
  apply congrArg (BitVec.ofNat 64)
  unfold TAG_CIRCUIT KIND_H_HT Site.tag
  omega

theorem queryEq {f g : Nat → BitVec 64} (eq : ∀ j < 8, f j = g j) :
    mkQuery 1 (by decide) f = mkQuery 1 (by decide) g := by
  have h : packWords (8*1) f = packWords (8*1) g := by
    apply BitVec.eq_of_toNat_eq
    rw [packWords_toNat,packWords_toNat]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [eq i (Finset.mem_range.mp hi)]
  unfold mkQuery
  rw [h]

theorem Site.wire {x : Site} (h : x.ok) :
    x.query = wireHN 3 0 x.i (x.k-1) x.n x.a x.b := by
  unfold query wireHN wireCircuit
  apply queryEq
  intro j hj
  interval_cases j
  · exact firstTag h
  all_goals rfl

def qLow (q : Query) := (unpackWord q.2 0).toNat % 65536
def LeafCall (q : Query) := qLow q ≠ 0x3200 ∧ qLow q ≠ 0x3a00

theorem qLow_one (w : Nat → BitVec 64) : qLow (mkQuery 1 (by decide) w) = (w 0).toNat % 65536 := by
  unfold qLow
  rw [query_word 1 (by decide) w (by decide : 0 < 8*1)]

attribute [local irreducible] siteBook Final.book
theorem LeafCall.outside {q : Query} (h : LeafCall q) : q ∉ siteBook ∧ q ∉ Final.book := by
  constructor
  · intro hq
    obtain ⟨x,hx,rfl⟩ := book_of_mem hq
    apply h.1
    have e := Site.tag_fields hx
    rw [Site.query,qLow_one,Site.words,BitVec.toNat_ofNat,Nat.mod_eq_of_lt e.1]
    exact e.2.2
  · intro hq
    obtain ⟨x,rfl⟩ := (Final.mem_book _).mp hq
    apply h.2
    rw [Pk.repeatQ,qLow_one]
    change (Pk.header 1).toNat % 65536 = 0x3a00
    decide +kernel

theorem leafHeader (k i j n b : Nat) (hk : k=0 ∨ k=1 ∨ k=9) :
    let v := (packHdr0 TAG_CIRCUIT k 3 i j n b).toNat % 65536
    v ≠ 0x3200 ∧ v ≠ 0x3a00 := by
  simp only [packHdr0,TAG_CIRCUIT,BitVec.toNat_ofNat]
  omega

theorem leafCirc (k i j n : Nat) (xs : List FieldTree.Node) (hk : k=0 ∨ k=1) :
    LeafCall (wireCircuit 1 (by decide) k 3 0 i j n xs) := by
  unfold LeafCall wireCircuit
  rw [qLow_one]
  exact leafHeader k i j n (hiMaskOf xs) (by omega)

theorem leafRepeat (i : Nat) (a : BitVec 256) : LeafCall (wireLeaf2 3 0 i a) := by
  unfold LeafCall wireLeaf2 wireRep
  rw [qLow_one]
  exact leafHeader 9 i 0 0 0 (by decide)

theorem leafCoeffs (i j : Nat) (sk : BitVec 128) : LeafCall (wirePrfHt 3 0 i j sk) := by
  unfold LeafCall wirePrfHt wirePrf
  rw [qLow_one]
  simp only [packHdr0,TAG_PRF,BitVec.toNat_ofNat,ite_true,ite_false,Bool.false_eq_true]
  omega

#print axioms Site.wire
#print axioms LeafCall.outside
end
end Alias29.Shortage
