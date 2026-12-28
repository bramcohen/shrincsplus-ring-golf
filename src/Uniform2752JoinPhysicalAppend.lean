import Uniform2752JoinPhysical

/-! Appending a physical slot preserves the old paths when old link words
survive. A tip has no child obligation. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Uniform2752.JoinProducer (Tree)
open JoinSweep (Issued AllSaved Covered Plan)
open Stores.UpperOffer (Entry)
open LowerFrames (seekPC)
open TopSeek (loc)
open LowerSeek (matchedIndex)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000


open JoinSweep (start start_align buffer room)
open LowerFrames (capacity)
open TopBatch (w small)
variable {l : Layer} {s t : MachineState} {j : Nat} {x y : Word} {n r : Nat → Nat}


def bump (n : Nat → Nat) (j : Nat) (k : Nat) := if k = j then n k + 1 else n k

theorem Point.mono (slot : Point l n j x) (le : n j ≤ r j) : Point l r j x := by
  obtain ⟨i,lt,eq⟩ := slot
  exact ⟨i,lt.trans_le le,eq⟩

theorem Point.bumped (slot : Point l n j x) (k : Nat) : Point l (bump n k) j x :=
  slot.mono (by unfold bump;split <;> omega)

theorem Point.split {k : Nat} (slot : Point l (bump n j) k x) :
    Point l n k x ∨ k = j ∧ x = w (start l j + 32*n j) := by
  obtain ⟨i,lt,rfl⟩ := slot
  by_cases old : i < n k
  · exact .inl ⟨i,old,rfl⟩
  unfold bump at lt
  split at lt
  · subst k
    rw [show i = n j by omega]
    exact .inr ⟨rfl,rfl⟩
  · omega

theorem Graph.append (g : Graph l n s) (room : n j < 2 * capacity l j)
    (old : ∀ i, 1 < i → 2*i+1 < LowerFrames.count l → ∀ x, Point l n i x →
      t.getMem (x+16) = s.getMem (x+16))
    (new : 2*j+1 < LowerFrames.count l →
      Lower.children t (w (start l j+32*n j)) = (x,y) ∧
      Point l n (2*j) x ∧ Point l n (2*j+1) y) :
    Graph l (bump n j) t := by
  constructor
  · intro k lo hi
    unfold bump
    split
    · subst k;omega
    · exact g.bound k lo hi
  · intro k lo hi z slot
    rcases slot.split with prev | ⟨rfl,rfl⟩
    · have same : Lower.children t z = Lower.children s z := by
        unfold Lower.children
        rw [old k lo hi z prev]
      rw [same]
      obtain ⟨a,b⟩ := g.edges k lo hi z prev
      exact ⟨a.bumped _,b.bumped _⟩
    · obtain ⟨eq,a,b⟩ := new hi
      rw [eq]
      exact ⟨a.bumped _,b.bumped _⟩

#print axioms Graph.append
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Physical
