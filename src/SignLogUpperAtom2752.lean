import SignLogUpperTrees2752
import SignLogRowDraw2752

/-! HT wire fields with a nonce on both tip packets. See SignLogUpperPorts2752.md. -/
namespace Uniform2752.GiveUp.LogRows.Orders.UpperModel
open Alias29.Shortage (Ans)
open Uniform2752.JoinTails (Fixed Site widths moduli)
open Uniform2752.CountScreen (data)
open Uniform2752.CapRowBounds (rowMod label120)
open ShrincsGolfCandidate.Match (cntS)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
open OwnerModel (labelDec label_mod label_low lhs rhs separate includeBoth)
open ShrincsGolf
open Uniform2752.Digest (Place)
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open LogRows (Header drawSplit digit upperDigits payload upper_bound)
set_option exponentiation.threshold 600

abbrev Inputs := Fin 1024 → Fin 8 × Fin (2^384)

inductive Atom where
  | first (j : Fin 1024) (n : Fin 8)
  | again (j : Fin 1024) (n : Fin 8) (a : Ans)
  | merge (h : Fin 10) (j : Fin 1024) (x y : Label)

def Atom.word (l : Inputs) (k : Fin 3) : Atom → ℕ
  | .first j n => 256 + 4096*k.val + 65536*j.val + 2^33*n.val + 2^40*(l j).1.val
  | .again j n _ => 2304 + 4096*k.val + 65536*j.val + 2^33*n.val
  | .merge h j _ _ => 512 + 4096*k.val + 65536*j.val + 2^28*h.val

def Atom.body (l : Inputs) : Atom → ℕ
  | .first j _ => (l j).2.val
  | .again _ _ a => a.toNat
  | .merge _ _ x y => x.val + 2^128*y.val

theorem Atom.fields (l : Inputs) (k : Fin 3) (a : Atom) :
    let w := a.word l k
    w < 2^64 ∧ w % 256 = 0 ∧ w / 4096 % 16 = k.val ∧
    (w / 256 % 16 = 1 ∨ w / 256 % 16 = 9 ∨ w / 256 % 16 = 2) := by
  cases a <;> simp only [word] <;> omega

theorem Atom.body_lt (l : Inputs) (a : Atom) : a.body l < 2^384 := by
  cases a <;> simp only [body] <;> omega

theorem Atom.unique (l : Inputs) (k : Fin 3) (a b : Atom)
    (w : a.word l k = b.word l k) (z : a.body l = b.body l) : a = b := by
  cases a <;> cases b <;> simp only [word, body] at w z
  · congr 1 <;> apply Fin.ext <;> omega
  · omega
  · omega
  · omega
  · congr 1
    · apply Fin.ext; omega
    · apply Fin.ext; omega
    · exact BitVec.eq_of_toNat_eq z
  · omega
  · omega
  · omega
  · congr 1 <;> apply Fin.ext <;> omega

def Atom.code (l : Inputs) (k : Fin 3) (p : Place) (a : Atom) :=
  a.word l k + 2^64 * upperDigits p k.castSucc + 2^128 * a.body l

theorem Atom.bound (l : Inputs) (k : Fin 3) (p : Place) (a : Atom) :
    a.code l k p < 2^512 := by
  have := (a.fields l k).1
  have := upper_bound p k.castSucc
  have := a.body_lt l
  unfold code
  omega

theorem Atom.parts (l : Inputs) (k : Fin 3) (p : Place) (a : Atom) :
    a.code l k p % 2^64 = a.word l k ∧
    a.code l k p / 2^64 % 2^64 = upperDigits p k.castSucc ∧
    a.code l k p / 2^128 = a.body l := by
  have := (a.fields l k).1
  have := upper_bound p k.castSucc
  unfold code
  omega

def Atom.query (l : Inputs) (k : Fin 3) (p : Place) (a : Atom) : Query :=
  ⟨0, BitVec.ofNat _ (a.code l k p)⟩

theorem Atom.read (l : Inputs) (k : Fin 3) (p : Place) (a : Atom) :
    (a.query l k p).2.toNat = a.code l k p := by
  change (BitVec.ofNat 512 (a.code l k p)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a.bound l k p)]

theorem Atom.query_inj (l : Inputs) (k : Fin 3) (p : Place) :
    Function.Injective (Atom.query l k p) := by
  intro a b e
  have eq := (a.read l k p).symm.trans ((congrArg (fun q : Query => q.2.toNat) e).trans (b.read l k p))
  apply Atom.unique l k
  · rw [← (a.parts l k p).1, ← (b.parts l k p).1, eq]
  · rw [← (a.parts l k p).2.2, ← (b.parts l k p).2.2, eq]

#print axioms Atom.fields
#print axioms Atom.body_lt
#print axioms Atom.unique
#print axioms Atom.bound
#print axioms Atom.parts
#print axioms Atom.read
#print axioms Atom.query_inj
end Uniform2752.GiveUp.LogRows.Orders.UpperModel
