import SignLogUpperBandMixed2752
import SignLogCapMomentPaidTimedPrefix2752
import SignLogInstalledUpper2752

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

section Installed
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.LogHeap.Logical (Inputs)
open Alias29.U2752.LogHeap.Logical.Upper (Catalog Loaded layerNumber load line model_lists)
open UpperModel (Atom index model number)
open Uniform2752.Digest (Place)

/-- The completed nondraw hash at the installed packet encoding. -/
def upperCompletedHash (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (fallback : Hash) : Hash :=
  let U := model (layerNumber l) (number (layerNumber l))
  completePacketWords
    (fun j w => (U.ask j w).map (Atom.query (load I) (layerNumber l) p)) words fallback

/-- The installed catalogue of the completed hash has the slot model's
root order as a prefix. The fallback can independently supply offers. -/
theorem upperCompleted_catalogue {l : Layer} {I : Inputs} {p : Place}
    (loaded : Loaded l I p)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (fallback : Hash) :
    let k := layerNumber l
    let U := model k (number k)
    (U.rootSlot words).Good (index k) → ¬ U.ovfSlot words →
    ∃ M, Catalog l I (upperCompletedHash l I p words fallback) M ∧
      (U.rootSlot words).order (index k) <+: (line l M 1).allPairs.map pack := by
  classical
  intro k U good safe
  let F := upperCompletedHash l I p words fallback
  let packet : Atom ↪ Query := ⟨Atom.query (load I) k p,Atom.query_inj (load I) k p⟩
  let z : Atom → Ans := fun a => F (packet a)
  have rawEq := RootModel.rawPhys_packet_complete U packet words fallback
  change U.rawPhys z = U.rawSlot words at rawEq
  have rootEq : U.rootOf z = U.rootSlot words := by
    unfold RootModel.rootOf RootModel.rootSlot
    rw [rawEq]
  have ovfEq : U.ovfOf z ↔ U.ovfSlot words := by
    unfold RootModel.ovfOf RootModel.ovfSlot
    rw [rawEq]
  have catalogs := model_lists (h := F) (z := z) loaded (Function.Embedding.refl Atom) (fun _ => rfl)
  change (U.rootOf z).Good (index k) → ¬ U.ovfOf z → ∃ M,
    Catalog l I F M ∧ (U.rootOf z).order (index k) <+: (line l M 1).allPairs.map pack at catalogs
  rw [rootEq,ovfEq] at catalogs
  exact catalogs good safe

open Alias29.U2752.OfferClass (packet words)
open Alias29.U2752.InstalledRows (replies)
open Alias29.U2752.SignerLog.Scan.TargetStages (rowIndex)
open Uniform2752.GiveUp.LogRows (digit upperDigits payload packet_inj)
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)

def completedOfferPacket (l : Layer) (p : Place) (x : Index) : Query :=
  let i := rowIndex l
  packet i.val (digit p i) (upperDigits p i) (payload x)

theorem completedOfferPacket_injective (l : Layer) (p : Place) :
    Function.Injective (completedOfferPacket l p) :=
  (packet_inj _ _ _).comp payload.injective

private def lowPacketByte (q : Query) : ℕ := (unpackWord q.2 0).toNat % 256

private theorem completedOfferPacket_byte (l : Layer) (p : Place) (x : Index) :
    lowPacketByte (completedOfferPacket l p x) = 4 := by
  unfold lowPacketByte completedOfferPacket packet
  rw [query_word 1 (by decide) _ (by decide : 0 < 8 * 1)]
  simp only [words,BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2^64)]
  omega

private theorem upperAtom_byte (l : Layer) (I : Inputs) (p : Place) (a : Atom) :
    lowPacketByte (a.query (load I) (layerNumber l) p) = 0 := by
  have low : (unpackWord (a.query (load I) (layerNumber l) p).2 0).toNat =
      a.word (load I) (layerNumber l) := by
    simp only [unpackWord,Nat.mul_zero,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
    rw [a.read]
    exact (a.parts (load I) (layerNumber l) p).1
  unfold lowPacketByte
  rw [low]
  exact (a.fields (load I) (layerNumber l)).2.1

theorem upperAtom_ne_completedOffer (l : Layer) (I : Inputs) (p : Place) (a : Atom) (x : Index) :
    a.query (load I) (layerNumber l) p ≠ completedOfferPacket l p x := by
  intro equal
  have bad := congrArg lowPacketByte equal
  rw [upperAtom_byte,completedOfferPacket_byte] at bad
  omega

/-- Assign words to distinct priced keys, with all other packets
delegated to the caller's fallback. -/
def offerCompletedHash (l : Layer) (p : Place) (keys : List Index)
    (answers : Fin keys.length → Ans) (fallback : Hash) : Hash :=
  completePacketWords (fun t _ => some (completedOfferPacket l p (keys[t.val]'t.isLt)))
    answers fallback

theorem offerCompletedHash_at (l : Layer) (p : Place) (keys : List Index)
    (answers : Fin keys.length → Ans) (fallback : Hash) (unique : keys.Nodup) (k : Fin keys.length) :
    offerCompletedHash l p keys answers fallback (completedOfferPacket l p (keys[k.val]'k.isLt)) =
      answers k := by
  let issued := fun t : Fin keys.length => completedOfferPacket l p (keys[t.val]'t.isLt)
  have inj : Function.Injective issued := by
    intro a b eq
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff unique).mp (completedOfferPacket_injective l p eq)
  unfold offerCompletedHash
  apply completePacketWords_at
  · intro t q h
    refine ⟨h,fun u earlier same => ?_⟩
    have eq := inj (Option.some.inj (same.trans h.symm))
    exact (Nat.ne_of_lt earlier) (congrArg Fin.val eq)
  · rfl

/-- The same completed hash has the data catalogue and all priced
offer values, since their packet sets are disjoint. -/
theorem upperCompleted_offer_at (l : Layer) (I : Inputs) (p : Place)
    (dataWords : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (keys : List Index) (offerWords : Fin keys.length → Ans) (fallback : Hash)
    (unique : keys.Nodup) (k : Fin keys.length) :
    replies (rowIndex l) p
      (upperCompletedHash l I p dataWords (offerCompletedHash l p keys offerWords fallback))
      (keys[k.val]'k.isLt) = offerWords k := by
  let U := model (layerNumber l) (number (layerNumber l))
  let q := completedOfferPacket l p (keys[k.val]'k.isLt)
  let f := offerCompletedHash l p keys offerWords fallback
  change upperCompletedHash l I p dataWords f q = offerWords k
  unfold upperCompletedHash
  have outside (t : Fin U.T) :
      (U.ask t dataWords).map (Atom.query (load I) (layerNumber l) p) ≠ some q := by
    intro e
    cases h : U.ask t dataWords with
    | none => simp [h] at e
    | some a =>
      have same : a.query (load I) (layerNumber l) p = q := by simpa [h] using e
      exact upperAtom_ne_completedOffer l I p a (keys[k.val]'k.isLt) same
  rw [completePacketWords_outside _ _ _ _ outside]
  exact offerCompletedHash_at l p keys offerWords fallback unique k

end Installed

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
#print axioms upperCompleted_catalogue
#print axioms upperCompleted_offer_at
#print axioms TimedCalls.replay_at_fuel
end
end Alias29.U2752.LogCap.Price
