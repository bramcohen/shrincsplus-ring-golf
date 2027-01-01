import Uniform2752NonceSelectedQueries

/-! See ReaderReachedPairs2752. -/
namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.TargetStages.Retry.A5 (callbackPair)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

theorem Traverse.Won.callbackPairEq {k : Layer} {I J : Inputs} {G : Heap}
    {v x : MachineState} (a : Traverse.Won k I G v) (b : Traverse.Won k J G x) :
    callbackPair v = callbackPair x := by
  obtain ⟨t,lt,vt⟩ := a.view
  obtain ⟨u,ru,xu⟩ := b.view
  obtain ⟨e17,e18⟩ := Traverse.RootHit.same lt ru
  have cell {i : ℕ} {p : Word} (h : Slot k G i p) :
      v.getMem (p+8) ++ v.getMem p = x.getMem (p+8) ++ x.getMem p := by
    have l := view_words lt.real vt h
    have m := words_eq lt.real ru.real h
    have r := view_words ru.real xu h
    rw [l.1,l.2.1,m.1,m.2.1,r.1,r.2.1]
  unfold callbackPair
  rw [vt.1,vt.2.1,xu.1,xu.2.1,← e17,← e18]
  exact Prod.ext (cell lt.root_slots.1) (cell lt.root_slots.2)

#print axioms Traverse.Won.callbackPairEq
end Alias29.U2752.LogHeap.Logical

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolfCandidate.S2795.Wire (query_word)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 10000

namespace ReturnChoice.Source
variable {l r : Receipt}

open _root_.Alias29.U2752.LogHeap.Logical (Inputs Heap)
open _root_.Alias29.U2752.LogHeap.Logical.Traverse (Won)
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Stores.OwnerOffer (query words)

theorem ownerPairOfQuery {a b : MachineState} (e : query a = query b) :
    callbackPair a = callbackPair b := by
  have word (j : ℕ) (hj : j < 8*1) : words a j = words b j := by
    have h := congrArg (fun q : Query => unpackWord q.2 j) e
    simpa only [query,query_word 1 le_rfl _ hj] using h
  unfold callbackPair
  have a2 : a.getMem (a.getReg .x17) = b.getMem (b.getReg .x17) := word 2 (by decide)
  have a3 : a.getMem (a.getReg .x17+8) = b.getMem (b.getReg .x17+8) := word 3 (by decide)
  have a4 : a.getMem (a.getReg .x18) = b.getMem (b.getReg .x18) := word 4 (by decide)
  have a5 : a.getMem (a.getReg .x18+8) = b.getMem (b.getReg .x18+8) := word 5 (by decide)
  rw [a2,a3,a4,a5]

structure Receipt.MatchedChoices (l r : Receipt) : Prop where
  owner : query l.v = query r.v
  upper : ∀ k : Layer, ∃ (I J : Inputs) (G : Heap),
    Won k I G (l.stop k) ∧ Won k J G (r.stop k)

theorem Receipt.MatchedChoices.pairs (c : l.MatchedChoices r) :
    ∀ i, l.r.pair i = r.r.pair i := by
  have upper (k : Layer) : callbackPair (l.stop k) = callbackPair (r.stop k) := by
    obtain ⟨_,_,_,a,b⟩ := c.upper k
    exact a.callbackPairEq b
  apply _root_.Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail.four
  · exact ownerPairOfQuery c.owner
  · exact upper .ht0
  · exact upper .ht1
  · exact upper .ht2

#print axioms ownerPairOfQuery
#print axioms Receipt.MatchedChoices.pairs
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
