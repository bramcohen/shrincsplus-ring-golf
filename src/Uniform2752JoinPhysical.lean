import Uniform2752JoinIssued
import Uniform2752JoinPaths

/-! Recover authentication trails using only physical slot bounds and
the two stored child pointers. Lazy and filtered lists may share a value. -/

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

def Point (l : Layer) (n : Nat → Nat) (j : Nat) (x : Word) :=
  ∃ i < n j, x = w (start l j + 32*i)

structure Graph (l : Layer) (n : Nat → Nat) (s : MachineState) : Prop where
  bound : ∀ j, 1 < j → j < LowerFrames.count l → n j ≤ 2 * capacity l j
  edges : ∀ j, 1 < j → 2*j+1 < LowerFrames.count l → ∀ x, Point l n j x →
    Point l n (2*j) (Lower.children s x).1 ∧ Point l n (2*j+1) (Lower.children s x).2

theorem Point.entry (slot : Point l n j x) (hi : j < LowerFrames.count l)
    (size : n j ≤ 2 * capacity l j) : Entry x := by
  obtain ⟨i,lt,rfl⟩ := slot
  have low : 0xc0000 ≤ start l j := (LowerFrames.list_span hi.le).1
  have al := start_align hi
  have bound := room hi
  unfold buffer at bound
  rw [Entry,TopBatch.small (by omega)]
  omega

theorem Graph.links (g : Graph l n s) (p : Place)
    (left : Point l n 2 x) (right : Point l n 3 y) : Batch.Links p l s x y := by
  obtain ⟨pairs,seg⟩ := Batch.trace_at (points := Point l n) (p := p) (l := l)
    (s := s) (j := 1) (z := (x,y)) (fun j lo hi a slot => by
      have ok := slot.entry hi (g.bound j lo hi)
      unfold Entry at ok
      unfold Lower.Cell
      omega) g.edges le_rfl le_rfl (Batch.route_start p l).1 left right
  exact seg.links

theorem Graph.stop (g : Graph l n s) (p : Place)
    (ctrl : s.getReg .x3 = 0xb2000) (pc : s.pc = (parent l).base)
    (left : Point l n 2 (s.getReg .x17)) (right : Point l n 3 (s.getReg .x18)) :
    Stop p l s := by
  have hi : 3 < LowerFrames.count l := by cases l <;> decide
  refine ⟨ctrl,.inr pc,fun _ _ => ⟨left.entry (by omega) (g.bound _ (by omega) (by omega)),
    right.entry hi (g.bound _ (by omega) hi)⟩,?_⟩
  intro _ _ _
  obtain ⟨ps,a,b,tr,lists⟩ := g.links p left right
  exact ⟨ps,a,b,tr,lists⟩

theorem Graph.move (g : Graph l n s)
    (mem : ∀ z : Word, 0xc0000 ≤ z.toNat → t.getMem z = s.getMem z) :
    Graph l n t := by
  refine ⟨g.bound,?_⟩
  intro i lo hi z slot
  have ok := slot.entry (by omega) (g.bound i lo (by omega))
  unfold Entry at ok
  have atLink : (z+16).toNat = z.toNat + 16 := by
    rw [BitVec.toNat_add_of_lt (by change z.toNat + 16 < 2^64; omega)]
    rfl
  have same : Lower.children t z = Lower.children s z := by
    unfold Lower.children
    rw [mem _ (by omega)]
  rw [same]
  exact g.edges i lo hi z slot

#print axioms Graph.stop
#print axioms Graph.move
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Physical
