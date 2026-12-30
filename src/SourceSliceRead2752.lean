import SourceCenterPowers2752
import Uniform2754ChainRimBook

/-! SourceLean2752.md, A single choice of powers in a histogram packet. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset _root_.Uniform2754.ChainRimPack
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 65536

namespace Bucket

def entry (p : Bucket) (short : Bool) (i : ℕ) :=
  let r := asLines p.rows i
  if short then shortRow r else r

def weight (p : Bucket) (i : ℕ) := extractBin p.freq i

def guardRows (p : Bucket) (short : Bool) :=
  (List.finRange p.size).all (fun i => decide ((p.entry short i.val).size ≤ 620000)) &&
    decide ((List.range p.size).foldl (fun a i => a + p.weight i) 0 ≤ 2025)

def slim (p : Bucket) (short : Bool) (k l t : ℕ) :=
  (List.range p.size).foldl
    (fun a i => a + p.weight i * (p.entry short i).slice k l t) 0

theorem read_sum (p : Bucket) (short : Bool) (q : ℕ) :
    p.read short q =
      ∑ i : Fin p.size, p.weight i.val * (p.entry short i.val).number q := by
  cases short
  · exact rangeFold p.size (fun i => p.weight i * (p.entry false i).number q)
  · exact rangeFold p.size (fun i => p.weight i * (p.entry true i).number q)

theorem slim_eq (p : Bucket) (short : Bool) (ok : p.guardRows short = true)
    (q j k l t : ℕ) (hq : q ≤ 28) (h : k+l+t=q) (hj : j ≤ q) :
    wordLimb (p.slim short k l t) j * (q.choose t * (q-t).choose l) =
    wordLimb (p.read short q) (j+cell q l t) := by
  rw [guardRows, Bool.and_eq_true, decide_eq_true_eq] at ok
  have fit (i : Fin p.size) : (p.entry short i.val).size ≤ 620000 :=
    of_decide_eq_true (List.all_eq_true.mp ok.1 i (List.mem_finRange _))
  have pop := ok.2
  rw [rangeFold] at pop
  rw [slim, rangeFold, read_sum]
  simp only [wordLimb, Nat.shiftRight_eq_div_pow, pow_mul]
  exact slice_eq (fun i : Fin p.size => p.entry short i.val)
    (fun i => p.weight i.val) fit pop hq h hj

def centerSum (p : Bucket) (short : Bool) (l t : ℕ) :=
  (List.range p.size).foldl
    (fun a i => a + p.weight i * (p.entry short i).centerWords l t) 0

def centerPart (p : Bucket) (short : Bool) (k l t : ℕ) :=
  centerClip (p.centerSum short l t >>> (16240*k)) 1

theorem centerPart_eq (p : Bucket) (short : Bool) (ok : p.guardRows short = true)
    (k l t : ℕ) (h : k+l+t ≤ 28) : p.centerPart short k l t = p.slim short k l t := by
  rw [guardRows,Bool.and_eq_true,decide_eq_true_eq] at ok
  have fit (i : Fin p.size) : (p.entry short i.val).size ≤ 620000 :=
    of_decide_eq_true (List.all_eq_true.mp ok.1 i (List.mem_finRange _))
  have pop := ok.2
  rw [rangeFold] at pop
  have base : 2^(16240*k) = centerBase^k := by
    rw [pow_mul,centerBase,scale,← pow_mul 2 560 29]
  rw [centerPart,centerClip_eq,pow_one,Nat.shiftRight_eq_div_pow,base,centerSum,rangeFold,slim,rangeFold]
  exact centerWords_extract (fun i : Fin p.size => p.entry short i.val)
    (fun i => p.weight i.val) fit pop h

def readPart (p : Bucket) (short : Bool) (q l t : ℕ) :=
  if 12 ≤ q ∧ 8 ≤ p.size then p.centerPart short (q-l-t) l t else p.slim short (q-l-t) l t

theorem readPart_eq (p : Bucket) (short : Bool) (ok : p.guardRows short = true)
    (q l t : ℕ) (hq : q ≤ 28) (h : l+t ≤ q) :
    p.readPart short q l t = p.slim short (q-l-t) l t := by
  unfold readPart
  split
  · exact centerPart_eq p short ok _ l t (by omega)
  · rfl

#print axioms centerSum
#print axioms centerPart
#print axioms centerPart_eq
#print axioms readPart
#print axioms readPart_eq

def column (p : Bucket) (short : Bool) (q l t j : ℕ) :=
  if q ≤ 28 ∧ l+t ≤ q ∧ j ≤ q ∧ p.guardRows short = true then
    wordLimb (p.readPart short q l t) j * (q.choose t * (q-t).choose l)
  else wordLimb (p.read short q) (j+cell q l t)

theorem column_eq (p : Bucket) (short : Bool) (q l t j : ℕ) :
    p.column short q l t j = wordLimb (p.read short q) (j+cell q l t) := by
  unfold column
  split
  next h =>
    rw [readPart_eq p short h.2.2.2 q l t h.1 h.2.1]
    exact slim_eq p short h.2.2.2 q j (q-l-t) l t h.1 (by omega) h.2.2.1
  next => rfl

#print axioms read_sum
#print axioms slim_eq
#print axioms column_eq
end Bucket
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
