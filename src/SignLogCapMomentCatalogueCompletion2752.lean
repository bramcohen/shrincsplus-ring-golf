import SignLogUpperBandMixed2752
import SignLogCapMomentPaidTimedPrefix2752

/-! Complete scheduled packet answers and replay a consumed signing prefix.
See docs/reduction/SharedHTCatalogueCompletion2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Uniform2752.Asked (calls eval_on_calls)
open Uniform2752.GiveUp.LogRows.Orders
noncomputable section
open Classical
set_option autoImplicit false

/-- Give scheduled requests their assigned word, keeping the fallback
answer for packets that the schedule does not issue. -/
def completePacketWords {Q : Type} {n : ℕ} (ask : Fin n → (Fin n → Ans) → Option Q)
    (words : Fin n → Ans) (fallback : Q → Ans) (q : Q) : Ans :=
  if hit : ∃ k, ask k words = some q then words (Classical.choose hit) else fallback q

theorem completePacketWords_outside {Q : Type} {n : ℕ}
    (ask : Fin n → (Fin n → Ans) → Option Q)
    (words : Fin n → Ans) (fallback : Q → Ans) (q : Q)
    (absent : ∀ k, ask k words ≠ some q) :
    completePacketWords ask words fallback q = fallback q := by
  exact dif_neg (fun ⟨k,h⟩ => absent k h)

theorem completePacketWords_at {Q : Type} {n : ℕ}
    (ask : Fin n → (Fin n → Ans) → Option Q)
    (words : Fin n → Ans) (fallback : Q → Ans)
    (fresh : ∀ k q, ask k words = some q → FreshAt ask k words q)
    {k : Fin n} {q : Q} (emitted : ask k words = some q) :
    completePacketWords ask words fallback q = words k := by
  have hit : ∃ j, ask j words = some q := ⟨k,emitted⟩
  unfold completePacketWords
  rw [dif_pos hit]
  let j := Classical.choose hit
  have read : ask j words = some q := Classical.choose_spec hit
  change words j = words k
  rcases lt_trichotomy j.val k.val with earlier | equal | later
  · exact False.elim ((fresh k q emitted).2 j earlier read)
  · rw [Fin.ext equal : j = k]
  · exact False.elim ((fresh j q read).2 k later emitted)

private theorem mapped_packet_eq {Q P : Type} (packet : Q ↪ P)
    {x : Option Q} {q : Q} (h : x.map packet = some (packet q)) : x = some q := by
  cases x with
  | none => cases h
  | some p =>
    exact congrArg some (packet.injective (Option.some.inj h))

/-- Transport a fresh schedule through an injective packet encoding. -/
theorem completePacketWords_packet {Q P : Type} {n : ℕ}
    (ask : Fin n → (Fin n → Ans) → Option Q) (packet : Q ↪ P)
    (words : Fin n → Ans) (fallback : P → Ans)
    (fresh : ∀ k q, ask k words = some q → FreshAt ask k words q)
    {k : Fin n} {q : Q} (emitted : ask k words = some q) :
    completePacketWords (fun j w => (ask j w).map packet) words fallback (packet q) = words k := by
  apply completePacketWords_at
  · intro j p hit
    cases raw : ask j words with
    | none => simp [raw] at hit
    | some r =>
      have e : packet r = p := by simpa [raw] using hit
      subst p
      exact ⟨hit,fun b earlier repeated =>
        (fresh j r raw).2 b earlier (mapped_packet_eq packet repeated)⟩
  · simp [emitted]

/-- Root model observations come from the same completed physical hash
under any injective encoding of its packet domain. -/
theorem RootModel.rawPhys_packet_complete {Q P V : Type} {i : Fin 4} (M : RootModel Q V i)
    (packet : Q ↪ P) (words : Fin M.T → Ans) (fallback : P → Ans) :
    M.rawPhys (fun q => completePacketWords (fun j w => (M.ask j w).map packet)
      words fallback (packet q)) = M.rawSlot words := by
  apply M.raw_coupled_eq
  intro k q read
  exact (completePacketWords_packet M.ask packet words fallback
    (fun j p => M.always_fresh j words p) read.1).symm

theorem TreeModel.evalPhys_complete {Q V : Type} (M : TreeModel Q V)
    (words : Fin M.T → Ans) (fallback : Q → Ans) :
    M.evalPhys (completePacketWords M.ask words fallback) = M.evalSlot words := by
  apply M.coupled_eq
  intro k q read
  exact (completePacketWords_at M.ask words fallback
    (fun j p => M.always_fresh j words p) read.1).symm

theorem RootModel.rawPhys_complete {Q V : Type} {i : Fin 4} (M : RootModel Q V i)
    (words : Fin M.T → Ans) (fallback : Q → Ans) :
    M.rawPhys (completePacketWords M.ask words fallback) = M.rawSlot words := by
  apply M.raw_coupled_eq
  intro k q read
  exact (completePacketWords_at M.ask words fallback
    (fun j p => M.always_fresh j words p) read.1).symm

theorem RootModel.complete_events {Q V : Type} {i : Fin 4} (M : RootModel Q V i)
    (words : Fin M.T → Ans) (fallback : Q → Ans) :
    M.rootOf (completePacketWords M.ask words fallback) = M.rootSlot words ∧
      (M.ovfOf (completePacketWords M.ask words fallback) ↔ M.ovfSlot words) := by
  unfold RootModel.rootOf RootModel.rootSlot RootModel.ovfOf RootModel.ovfSlot
  rw [RootModel.rawPhys_complete]

theorem calls_on_calls {A : Type} (h f : Hash) (p : OracleComp HashSpec A)
    (agree : ∀ q ∈ calls h p, f q = h q) : calls f p = calls h p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q next ih =>
    have hq : f q = h q := agree q (List.mem_cons_self ..)
    change q :: calls f (next (f q)) = q :: calls h (next (h q))
    rw [hq,ih (h q) (fun r hr => agree r (List.mem_cons_of_mem _ hr))]

/-- Agreement up to the endpoint transfers the finite execution at its
original fuel, including the complete ordered call list and evaluation. -/
theorem TimedCalls.replay_at_fuel {h f : Hash} {im : Image} {s t : MachineState}
    {qs : List Query} (run : TimedCalls h im s t qs)
    (agree : ∀ q ∈ qs, f q = h q) :
    ∃ n, calls h (execute im n s) = qs ∧ calls f (execute im n s) = qs ∧
      evalWithAnswerFn f (execute im n s) = evalWithAnswerFn h (execute im n s) ∧
      (evalWithAnswerFn f (execute im n s)).exit = .unfinished ∧
      (evalWithAnswerFn f (execute im n s)).state = t := by
  obtain ⟨n,finish,splits⟩ := run
  have listed := splits 0
  rw [Nat.zero_add] at listed
  change _ = qs ++ [] at listed
  rw [List.append_nil] at listed
  have same : ∀ q ∈ calls h (execute im n s), f q = h q := by rwa [listed]
  have evaluated := eval_on_calls h f (execute im n s) same
  refine ⟨n,listed,(calls_on_calls h f (execute im n s) same).trans listed,evaluated,?_⟩
  rw [evaluated]
  exact finish

#print axioms RootModel.complete_events
#print axioms RootModel.rawPhys_packet_complete
#print axioms TimedCalls.replay_at_fuel
end
end Alias29.U2752.LogCap.Price
