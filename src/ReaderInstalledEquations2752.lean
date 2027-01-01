import SignLogRingReadLayer2752
import ReaderInstalledForwardLine2752

/-! See docs/reduction/ReaderInstalledProducer2752.md §23. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

namespace RowRead
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Accepted)
open Verifier.Unary (Node)
open Verifier.Descriptors (profileIndex)
variable {A : Accepted} {h : Hash} {sig : Wire.Sig2752 (profileIndex A)}

open RingRows (degree width w)
open RingRows.Twin (initial seedNode cutNode closeAt closePlain pairQuery)

def chainLen (j : ℕ) := if j = 45 then 35 else Forward.rowCap j
def inputRad (j k : ℕ) : BitVec 64 := if j = 45 ∧ k = 35 then 135 else 131

abbrev Nodes := ℕ → ℕ → ℕ → Node

def childrenAt (V : Nodes) (j i : ℕ) :=
  (V (j+1) (2*i%2049) 0,V (j+1) ((2*i+1)%2049) 0)

variable {V : Nodes} {lo hi : BitVec 64} {j i n k : ℕ}

structure Equations (h : Hash) (A : Accepted) (lo hi : BitVec 64) (V : Nodes) : Prop where
  seed : ∀ i, i < width (Forward.depth A) 45 →
    V 45 i 35 = seedNode (h (Unary.query (Unpack.tag A)
      (w (initial i 45) + w (256*35)) ⟨lo,hi,0⟩))
  pair : ∀ j, 2 ≤ j → j < 45 → ∀ i, i < width (Forward.depth A) j →
    V j i (chainLen j) = Unary.decode (h (pairQuery (Unpack.tag A)
      (w (initial i j+256*chainLen j)) (childrenAt V j i).1 (childrenAt V j i).2)) 131
  link : ∀ j, 2 ≤ j → j ≤ 45 → ∀ i, i < width (Forward.depth A) j →
    ∀ k, k < chainLen j → V j i k = Unary.decode
      (h (Unary.query (Unpack.tag A) (Unary.tag (w (initial i j)) k)
        (V j i (k+1)))) (inputRad j (k+1))

theorem Equations.cut (eq : Equations h A lo hi V) (low : 2 ≤ j) (high : j ≤ 45)
    (inside : i < width (Forward.depth A) j) (hn : n ≤ chainLen j) (hk : k ≤ n) :
    cutNode h (Unpack.tag A) (w (initial i j)) k n (inputRad j n) (V j i n) = V j i k := by
  induction n with
  | zero =>
    have z : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    rw [cutNode]
    by_cases same : k = n+1
    · subst k
      rw [if_pos rfl]
    · have rad : inputRad j n = 131 := by
        unfold inputRad
        apply if_neg
        rintro ⟨rfl,rfl⟩
        change 36 ≤ 35 at hn
        omega
      rw [if_neg same,← eq.link j low high i inside n hn,← rad]
      exact ih (by omega) (by omega)

theorem cutZero (h : Hash) (hd base : BitVec 64) (n : ℕ) (rad : BitVec 64) (x : Node) :
    cutNode h hd base 0 n rad x = closeAt h hd base rad n x := by
  induction n generalizing rad x with
  | zero => rfl
  | succ n ih =>
    rw [cutNode,if_neg (show 0 ≠ n+1 by omega),ih,closePlain,closeAt]

theorem childInside {d b : ℕ} (inside : i < width d j) (hb : b ≤ 1) :
    (2*i+b)%2049 < width d (j+1) := by
  have small := (lt_min_iff.mp inside).1
  apply lt_min _ (Nat.mod_lt _ (by decide))
  apply lt_of_le_of_lt (Nat.mod_le _ _)
  rw [show d+(j+1)+1 = d+j+1+1 by omega,pow_succ]
  omega

#print axioms Equations.cut
#print axioms cutZero
#print axioms childInside
end RowRead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
