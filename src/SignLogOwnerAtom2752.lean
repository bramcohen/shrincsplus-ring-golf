import SignLogOwnerModel2752
import SignLogKeys2752
import Uniform2752MaskClasses

/-! Physical packet arguments. See SignLogOwnerPorts2752.md. -/
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open ShrincsGolf
open Uniform2754.Calls
open Uniform2752.Digest (Place)
open Alias29.U2752.SignerLog
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 600

inductive Atom where
  | ring (row : Fin 2) (site : Fin 256) (degree : Fin 8) (nonce : Fin 5)
      (x y : Endpoint)
  | tip (owner : Fin 64) (x y : Endpoint)
  | merge (height : Fin 5) (index : Fin 32) (x y : Label)

def position (p : Place) : Wire.Place :=
  ⟨Keys.pos p, lt_trans (Keys.pos_lt p) (by decide)⟩

def Atom.code (p : Place) : Atom → ℕ
  | .ring r i d n x y => Wire.Ring.packet ⟨Wire.widen (position p),r,i,d,n,x,y⟩
  | .tip o x y => Wire.Root.packet ⟨Wire.widen (position p),o,x,y⟩
  | .merge h j x y => Wire.upper (position p) (.merge h j) (widen x) (widen y)

theorem Atom.bound (p : Place) (a : Atom) : a.code p < 2^512 := by
  cases a with
  | ring => exact Wire.Ring.bound _
  | tip => exact Wire.Root.bound _
  | merge => exact Wire.upper_bound _ _ _ _

theorem Atom.code_inj (p : Place) : Function.Injective (Atom.code p) := by
  intro a b e
  cases a <;> cases b <;> simp only [Atom.code] at e
  · have eq := Wire.Ring.unique e
    cases eq
    rfl
  · exact (Wire.separate _ _ e).elim
  · exact (Wire.upper_ring _ _ _ _ _ e.symm).elim
  · exact (Wire.separate _ _ e.symm).elim
  · have eq := Wire.Root.unique e
    cases eq
    rfl
  · exact (Wire.upper_root _ _ _ _ _ e.symm).elim
  · exact (Wire.upper_ring _ _ _ _ _ e).elim
  · exact (Wire.upper_root _ _ _ _ _ e).elim
  · obtain ⟨_,c,x,y⟩ := Wire.upper_unique e
    have xx := congrArg shrink x
    have yy := congrArg shrink y
    rw [shrink_widen,shrink_widen] at xx yy
    cases c
    cases xx
    cases yy
    rfl

def Atom.query (p : Place) (a : Atom) : Query := ⟨0,BitVec.ofNat _ (a.code p)⟩

theorem Atom.read (p : Place) (a : Atom) : (a.query p).2.toNat = a.code p := by
  change (BitVec.ofNat 512 (a.code p)).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (a.bound p)]

theorem Atom.query_inj (p : Place) : Function.Injective (Atom.query p) := by
  intro a b e
  apply Atom.code_inj p
  exact (a.read p).symm.trans ((congrArg (fun q : Query => q.2.toNat) e).trans (b.read p))

def firstWord (q : Query) := (unpackWord q.2 0).toNat
def secondWord (q : Query) := (unpackWord q.2 1).toNat

theorem Atom.first (p : Place) (a : Atom) :
    firstWord (a.query p) = a.code p % 2^64 := by
  simp only [firstWord,unpackWord,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,
    Atom.read,Nat.mul_zero,Nat.pow_zero,Nat.div_one]

theorem Atom.second (p : Place) (a : Atom) :
    secondWord (a.query p) = a.code p / 2^64 % 2^64 := by
  simp only [secondWord,unpackWord,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,
    Atom.read,Nat.mul_one]

#print axioms Atom.bound
#print axioms Atom.code_inj
#print axioms Atom.read
#print axioms Atom.query_inj
#print axioms Atom.first
#print axioms Atom.second
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
