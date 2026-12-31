import SignLogUpperPosition2752

/-! The eight little-endian words at a heap read. See SignLogUpperHeap2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
open Signer.Scan.Attached (Layer)
open LowerFrames (w count choose)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (upperDigits)
open Uniform2752.GiveUp.LogRows.Orders
open UpperModel (Atom)
open Alias29.Shortage (Ans)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 600

def six (a b c d e f : Word) :=
  a.toNat + b.toNat*2^64 + c.toNat*2^128 + d.toNat*2^192 + e.toNat*2^256 + f.toNat*2^320

theorem six_lt (a b c d e f : Word) : six a b c d e f < 2^384 := by
  unfold six
  omega

def load (I : Inputs) : UpperModel.Inputs := fun j =>
  let t := I.triple j.val
  (⟨((t 2).toNat + 2*(t 5).toNat + 4*(t 8).toNat) % 8,Nat.mod_lt _ (by decide)⟩,
    ⟨six (t 0) (t 1) (t 3) (t 4) (t 6) (t 7),six_lt ..⟩)

theorem flags (I : Inputs) (j : Fin 1024)
    (bits : ∀ k ∈ [2,5,8], (I.triple j.val k).toNat < 2) :
    (load I j).1.val =
      (I.triple j.val 2).toNat + 2*(I.triple j.val 5).toNat + 4*(I.triple j.val 8).toNat := by
  have := bits 2 (by simp)
  have := bits 5 (by simp)
  have := bits 8 (by simp)
  exact Nat.mod_eq_of_lt (by omega)

theorem join_word (x y : Word) (d : ℕ) (lo : x.toNat < 2^d) (hi : y.toNat * 2^d < 2^64) :
    (x ||| (y <<< d)).toNat = x.toNat + y.toNat * 2^d := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft,
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; exact hi), nat_lor_eq_add_of_shift lo]

theorem shifted (x : Word) (d : ℕ) (hi : x.toNat * 2^d < 2^64) :
    (x <<< d).toNat = x.toNat * 2^d := by
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hi]

theorem six_answer (v : Ans) :
    six (v.extractLsb' 0 64) (v.extractLsb' 64 64) (v.extractLsb' 128 64)
      (v.extractLsb' 192 64) 0 0 = v.toNat := by
  simp only [six,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,show (0 : Word).toNat = 0 from rfl]
  omega

theorem six_pair (x y : Rec) :
    six x.lo x.hi y.lo y.hi 0 0 = value x + 2^128 * value y := by
  simp only [six, value, show (0 : Word).toNat = 0 from rfl]
  omega

theorem eight (f : ℕ → Word) :
    (packWords 8 f).toNat = (f 0).toNat + 2^64*(f 1).toNat +
      2^128*six (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) := by
  simp only [packWords_toNat, Finset.sum_range_succ, Finset.sum_range_zero, six]
  omega

theorem read_query (f : ℕ → Word) (I : Inputs) (k : Fin 3) (p : Place) (x : Atom)
    (hd : (f 0).toNat = x.word (load I) k) (tree : (f 1).toNat = upperDigits p k.castSucc)
    (body : six (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) = x.body (load I)) :
    mkQuery 1 le_rfl f = x.query (load I) k p := by
  suffices eq : packWords 8 f = BitVec.ofNat 512 (x.code (load I) k p) from
    congrArg (fun v : BitVec 512 => (⟨0,v⟩ : Query)) eq
  apply BitVec.eq_of_toNat_eq
  rw [eight, hd, tree, body, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (x.bound (load I) k p)]
  rfl

#print axioms six_lt
#print axioms flags
#print axioms join_word
#print axioms shifted
#print axioms six_answer
#print axioms six_pair
#print axioms eight
#print axioms read_query
end Alias29.U2752.LogHeap.Logical.Upper
