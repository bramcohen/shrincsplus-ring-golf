import Uniform2754OrdinaryHistoryProbeTreeOrdinal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Tree
def layer : Boundary → ℕ
  | .joint d => d+1
  | .inside _ e => layer e+1
def index : Boundary → ℕ
  | .joint d => 2^d
  | .inside b e => b.toNat * 2^layer e + index e

theorem indexBound (e : Boundary) : 0 < index e ∧ index e < 2^layer e := by
  induction e with
  | joint d =>
    have a : 0 < (2:ℕ)^d := by positivity
    rw [index,layer,pow_succ]
    omega
  | inside b e ih =>
    cases b <;> simp only [index,layer,pow_succ,Bool.toNat_false,Bool.toNat_true,one_mul,
      zero_mul] <;> omega

theorem addressLen (e : Boundary) (b : Bool) :
    (address e b).length=layer e+1 := by
  induction e with
  | joint d => simp [address,layer]
  | inside c e ih => simp [address,layer,ih]

theorem ones (d : ℕ) : ordinal (List.replicate d true)+1=2^d := by
  induction d with
  | zero => simp [ordinal]
  | succ d ih =>
    rw [List.replicate_succ,ordinal,List.length_replicate,pow_succ]
    simp
    omega

theorem zeros (d : ℕ) : ordinal (List.replicate d false)=0 := by
  induction d with
  | zero => simp [ordinal]
  | succ d ih => simp [List.replicate_succ,ordinal,ih]

theorem addressNum (e : Boundary) (b : Bool) :
    ordinal (address e b)+(!b).toNat=2*index e := by
  induction e with
  | joint d =>
    cases b <;> simp [address,index,ordinal,ones,zeros,pow_succ] <;> ring
  | inside c e ih =>
    rw [address,index,ordinal,addressLen,pow_succ,add_assoc,ih]
    ring
#print axioms addressNum
end Seam.Tree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
