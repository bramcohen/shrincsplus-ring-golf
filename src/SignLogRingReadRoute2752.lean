import SignLogRingReadDigits2752

/-! See docs/reduction/SignLogRingRead2752.md. -/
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

def active (A : Accepted) (j : ℕ) :=
  Forward.column (Forward.seed A) (Forward.route A) (j+1)

def other (A : Accepted) (j : ℕ) :=
  Forward.sibling (Forward.seed A) (Forward.route A) j

def left (A : Accepted) (j : ℕ) :=
  2 * Forward.column (Forward.seed A) (Forward.route A) j % 2049

def right (A : Accepted) (j : ℕ) :=
  (2 * Forward.column (Forward.seed A) (Forward.route A) j + 1) % 2049

def children (A : Accepted) (j : ℕ) (v : ℕ → Node) :=
  (v (left A j),v (right A j))

theorem childOrder (A : Accepted) (j : ℕ) (v : ℕ → Node) :
    children A j v = if Forward.direction (Forward.route A) j = 0 then
      (v (active A j),v (other A j)) else (v (other A j),v (active A j)) := by
  have bound := Forward.direction_lt (Forward.route A) j
  unfold children left right active other
  rw [Forward.column,Forward.sibling]
  by_cases e : Forward.direction (Forward.route A) j = 0
  · simp only [e,if_true,Nat.add_zero,Nat.sub_zero]
  · have one : Forward.direction (Forward.route A) j = 1 := by omega
    simp [one]

def first (A : Accepted) := 2 * (4 * Forward.seed A +
    2 * Forward.direction (Forward.route A) 0 + Forward.direction (Forward.route A) 1)

theorem route (A : Accepted) : left A 2 = first A ∧ right A 2 = first A + 1 ∧
    first A + 1 < 8 * 2^Forward.depth A := by
  have small := Forward.seed_small A
  have lim := Forward.seed_lt A
  have lo := Forward.direction_lt (Forward.route A) 0
  have hi := Forward.direction_lt (Forward.route A) 1
  unfold left right first
  simp only [Forward.column]
  omega

theorem address (A : Accepted) :
    let p := Signer.MenuMiss.row (Forward.seed A)
      (Forward.direction (Forward.route A) 0) (Forward.direction (Forward.route A) 1)
    p = Row2.dst .labels (first A) ∧ p+32 = Row2.dst .labels (first A+1) := by
  dsimp only
  constructor
  · unfold Signer.MenuMiss.row Signer.MenuMiss.w Row2.dst Row2.word first
    congr 1
    omega
  · change Signer.MenuMiss.w _ + Signer.MenuMiss.w 32 = _
    rw [Signer.MenuMiss.add,Row2.dst]
    unfold Signer.MenuMiss.w Row2.word first
    congr 1
    omega

theorem copied {a : MachineState} {v : ℕ → Node}
    (data : ∀ m, m < 8 * 2^Forward.depth A → ordinaryNode a (Row2.dst .labels m) = v m) :
    let p := Signer.MenuMiss.row (Forward.seed A)
      (Forward.direction (Forward.route A) 0) (Forward.direction (Forward.route A) 1)
    (ordinaryNode a p,ordinaryNode a (p+32)) = children A 2 v := by
  obtain ⟨l,r,hi⟩ := route A
  obtain ⟨x,y⟩ := address A
  dsimp only [children]
  rw [y,x,l,r,data _ hi,data _ (by omega)]

#print axioms childOrder
#print axioms route
#print axioms address
#print axioms copied
end RowRead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
