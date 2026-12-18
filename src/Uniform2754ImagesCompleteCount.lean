import Uniform2754ImagesBottom
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
open Alias29.U2754.Digest (Place Answer)
open Alias29.Images.Tree (seed128)
open Alias29.Images.FieldTree (Node)
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 13000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 600
attribute [local irreducible] book

def halfBase (d : ℕ → Node) (j : ℕ) : Wire.Base :=
  (((d j).toFin,(d (j+1)).toFin),((d (j+2)).toFin,(d (j+3)).toFin))
def starts (key : BitVec 128) (c : Context) (_ : Answer) (s : Place) : Wire.Bases :=
  let d := down key s c 43
  fun o => (halfBase d (8*o.val),halfBase d (8*o.val+4))

theorem starts_eq (key : BitVec 128) (c : Context) (a : Answer) (s : Place) :
    starts key (initialData c) a s = starts key c a s := by
  unfold starts
  rw [down_eq]

theorem endpoints (s : Place) (i : ℕ) (hi : i < (Uniform2754.Calls.Digest.width s).owners)
    (k : Fin 8) : 8*i+k.val < Alias29.Images.Ring.width (profile s) 2 := by
  unfold profile
  cases h : Uniform2754.Calls.Digest.width s <;> rw [h] at hi <;>
    simp only [ht,Width.owners,Alias29.Images.Ring.width] at * <;> omega

def blank (_ : Context) : Hypertree.Path :=
  let f := (decode (fun _ => 0)).2
  Fixed.path (0,0,0,0) f

def count (sk : SecretKey) (m : Message) :=
  singleCount sk m (2^26) (by decide) (seed128 sk) (fixedBuild (starts (seed128 sk))) blank

theorem moment (sk : SecretKey) (m : Message) :
    (𝔼 c,R ^ count sk m c) < (2:ℝ)^16 :=
  targetBound sk m _ _

theorem tail (sk : SecretKey) (m : Message) :
    let p := 𝔼 c, if Alias29.Cycles.cutoff < count sk m c then (1:ℝ) else 0
    p ≤ 1/(2:ℝ)^388 ∧ (2:ℝ)^256*p ≤ 1/(2:ℝ)^132 :=
  cutoff sk m (2^26) (by decide) (seed128 sk) (fixedBuild (starts (seed128 sk))) blank
#print axioms starts_eq
#print axioms endpoints
#print axioms moment
#print axioms tail
end
end Alias29.U2754.Images.Bank
