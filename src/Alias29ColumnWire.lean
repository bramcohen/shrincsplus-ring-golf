import Alias29ColumnSites
import Alias29PkCore
namespace Alias29.Shortage
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images
set_option maxRecDepth 14000
set_option maxHeartbeats 1550000
set_option exponentiation.threshold 10000
noncomputable section
namespace Site

def tag (x : Site) := 0x3200 + 65536*x.i + 2^28*(x.k-1) + 2^33*x.n +
   2^40*(x.a.toNat / 2^128) + 2^41*(x.b.toNat / 2^128)

def words (x : Site) : Nat → BitVec 64
  | 0 => BitVec.ofNat 64 x.tag
  | 2 => x.a.extractLsb' 0 64
  | 3 => x.a.extractLsb' 64 64
  | 4 => x.b.extractLsb' 0 64
  | 5 => x.b.extractLsb' 64 64
  | _ => 0
def query (x : Site) := mkQuery 1 (by decide) x.words

theorem tag_fields {x : Site} (h : x.ok) :
    x.tag < 2^64 ∧ x.tag % 2^32 < 2^31 ∧ x.tag % 65536 = 0x3200 := by
  have ha := x.a.isLt
  have hb := x.b.isLt
  unfold Site.ok at h
  unfold tag
  omega

theorem extract {x y : Site} (h : x.query = y.query) {j : Nat} (hj : j < 8) :
    x.words j = y.words j := by
  have e := congrArg (fun q : Query => unpackWord q.2 j) h
  simp only [query,query_word 1 (by decide) _ hj] at e
  exact e

theorem separate {x y : Site} (a : x.ok) (b : y.ok) (e : x.tag = y.tag) :
    x.k = y.k ∧ x.i = y.i ∧ x.n = y.n ∧
    x.a.toNat/2^128 = y.a.toNat/2^128 ∧ x.b.toNat/2^128 = y.b.toNat/2^128 := by
  have ha := x.a.isLt
  have hb := y.a.isLt
  unfold Site.ok at a b
  unfold tag at e
  omega
theorem limbs {x y : Node} (h : x.toNat/2^128 = y.toNat/2^128)
    (l : x.extractLsb' 0 64 = y.extractLsb' 0 64)
    (m : x.extractLsb' 64 64 = y.extractLsb' 64 64) : x = y := by
  have a := congrArg BitVec.toNat l
  have b := congrArg BitVec.toNat m
  simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,pow_zero,Nat.div_one] at a b
  apply BitVec.eq_of_toNat_eq
  omega
theorem inj {x y : Site} (a : x.ok) (b : y.ok) (e : x.query = y.query) : x = y := by
  have h := congrArg BitVec.toNat (extract e (j:=0) (by decide))
  simp only [words,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (tag_fields a).1,
    Nat.mod_eq_of_lt (tag_fields b).1] at h
  obtain ⟨hk,hi,hn,hl,hr⟩ := separate a b h
  have l := limbs hl (extract e (j:=2) (by decide)) (extract e (j:=3) (by decide))
  have r := limbs hr (extract e (j:=4) (by decide)) (extract e (j:=5) (by decide))
  cases x; cases y; simp_all only

theorem merge_ne {x : Site} (h : x.ok) (p : BitVec 128 × BitVec 128) : x.query ≠ Pk.merge p := by
  intro e
  have eq := congrArg (fun q : Query => (unpackWord q.2 0).toNat) e
  simp only [query,Pk.merge,query_word 1 (by decide) _ (j:=0) (by decide),words,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (tag_fields h).1] at eq
  have ht := (tag_fields h).2.1
  change x.tag = 2147496448 at eq
  omega

theorem repeat_ne {x : Site} (h : x.ok) (j : Nat) (a : Ans) : x.query ≠ Pk.repeatQ j a := by
  intro e
  have eq := congrArg (fun q : Query => (unpackWord q.2 0).toNat) e
  simp only [query,Pk.repeatQ,query_word 1 (by decide) _ (j:=0) (by decide),words,Pk.header,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (tag_fields h).1] at eq
  have ht := (tag_fields h).2.2
  omega
#print axioms inj
#print axioms merge_ne
#print axioms repeat_ne
end Site
end
end Alias29.Shortage
