import SignLogCapChildUsed2752
import SignLogCapWalkBank2752
import SignLogCapChildCutLinks2752

/-! Both directories survive allocation of a fresh record. The terminal
of each old chain differs from the fresh link. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LogHeads.Bucket.Site (head)
open LogHeads.Bucket.Site.ChildInsert (Layout PairMemory)
open LogHeads.Append (pointer)
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 1600000

variable {s t : MachineState} {ps : Fin 128 → List Word} {ends : Fin 128 → Word}
    {H i j : Nat} {L : Layout H} {c : Nat → Nat} {live : Word → Prop}

theorem Heads.zero (L : Layout H) (hi : 2 ≤ i) (cap : L.cap i = 12250)
    (zero : ∀ k, pointer s (head (L.limit i) k) = 0) :
    Heads s (head (L.limit i)) live (fun _ => []) (head (L.limit i)) := by
  have room := L.limit_room hi cap
  refine Heads.clear ?_ zero ?_
  · intro k
    apply accessValid_of_nat <;> rw [L.head_nat hi cap] <;> (try unfold MEMORY_BYTES) <;> omega
  · intro k m eq
    have e := congrArg BitVec.toNat eq
    rw [L.head_nat hi cap,L.head_nat hi cap] at e
    exact Fin.ext (by omega)

theorem Heads.allocated (a : Heads s (head (L.limit i)) live ps ends)
    (hi : 2 ≤ i) (cap : L.cap i = 12250)
    (same : PairMemory s t) (lo : 2 ≤ j) (room : c j < L.cap j)
    (pos : (TopHash.slot s).toNat = L.slot j (c j))
    (used : ∀ x, live x → L.used c x) :
    Heads t (head (L.limit i)) live ps ends ∧ ∀ k, ends k ≠ TopHash.slot s+28 := by
  have slot : L.occupiedSpace (TopHash.slot s) := ⟨j,c j,lo,room,pos⟩
  have cells := fun k => same.headCell L hi cap k slot
  refine ⟨a.move (fun k => (cells k).1) ?_,
    a.bank.space (fun k => (cells k).2) (fun h => L.unused lo room pos (used _ h))⟩
  intro x hx
  exact same.tail ((L.used_pool c).entry x (used x hx)) (L.margins lo room pos x (used x hx))

#print axioms Heads.zero
#print axioms Heads.allocated
end Alias29.U2752.LogCap.OwnerWalk
