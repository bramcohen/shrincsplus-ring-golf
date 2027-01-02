import SignLogUpperPredictor2752

/-! The modeled root order and the physical tape agree on their common prefix.
See docs/reduction/SharedNativeOfferPrediction2752.md. -/

namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Preserved)
open Uniform2752.GiveUp.LogRows.Orders (Label Index pack)
open Upper (Predicts Walk Catalog ReadsRoot Demand line)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

private theorem predicted_round {ι : Type} {l : Layer} {I : Inputs} {h : Hash} {o : MachineState}
    {f : ι → Ans} {A : Config → List ι → Prop} {H : Heap} {x : ι} {xs : List ι}
    (pred : Predicts l I h o f A) (round : NativeOfferRound l I h H)
    (start : A ⟨H,.seek,L₀⟩ (x::xs)) (frame : Preserved o round.state) :
    h round.offer.packet = f x ∧ A ⟨round.offer.heap,.seek,L₀⟩ xs := by
  let c : Config := ⟨H,.seek,L₀⟩
  let P := detPhases (I := I) (h := h) (Offer := RootHit l I) (books_true l) (fun _ _ r => r)
  have init : P.Real c round.start := ⟨⟨round.seek,trivial,round.shape⟩,fun no => by cases no⟩
  have reached := (P.reach (fun q => A q (x::xs))
    (fun q s live go inv => pred.step q s x xs live go inv) init start round.stop.early round.n le_rfl).1
  obtain ⟨_,read,next⟩ := pred.emit _ x xs round.state reached round.stop.done round.hit frame
  exact ⟨read,next⟩

/-- The actual and predicted answers agree up to the shorter of their two lists. -/
theorem NativeOfferTape.predicts_common_prefix {ι : Type} {l : Layer} {I : Inputs} {h : Hash}
    {o : MachineState} {f : ι → Ans} {A : Config → List ι → Prop}
    {H : Heap} {qs : List Query} {offers : List (NativeOffer l I)} {indices : List ι}
    (tape : NativeOfferTape l I h H qs offers) (pred : Predicts l I h o f A)
    (start : A ⟨H,.seek,L₀⟩ indices) (frames : ∀ r ∈ offers, Preserved o r.state) :
    (offers.map (fun r => h r.packet)).take indices.length = (indices.map f).take offers.length := by
  induction tape generalizing indices with
  | miss => simp
  | final round =>
    cases indices with
    | nil => simp
    | cons x xs =>
      obtain ⟨read,_⟩ := predicted_round pred round start (frames round.offer (by simp))
      simp [read]
  | more round _ tail ih =>
    cases indices with
    | nil => simp
    | cons x xs =>
      obtain ⟨read,next⟩ := predicted_round pred round start (frames round.offer (by simp))
      have rest := ih next (fun r mem => frames r (List.mem_cons_of_mem _ mem))
      simp only [List.map_cons,List.length_cons,List.take_succ_cons,read,rest]

/-- The catalogue starts on the empty installed heap before its first descent. -/
theorem walk_zero_seek {l : Layer} {M : ℕ → List Label} {indices : List Index}
    (order : indices <+: (line l M 1).allPairs.map pack) :
    Walk l M ⟨H₀,.seek,L₀⟩ indices := by
  refine ⟨0,(Upper.board_initial l M).shift 1,?_,?_⟩
  · intro j up lower
    have ancestor := up.le
    omega
  · simpa only [Demand,List.drop_zero] using order

theorem NativeOfferTape.catalog_common_prefix {l : Layer} {I : Inputs} {h : Hash}
    {o : MachineState} {M : ℕ → List Label} {f : Index → Ans}
    {qs : List Query} {offers : List (NativeOffer l I)} {indices : List Index}
    (tape : NativeOfferTape l I h H₀ qs offers) (cat : Catalog l I h M)
    (reads : ReadsRoot l I h o f) (order : indices <+: (line l M 1).allPairs.map pack)
    (frames : ∀ r ∈ offers, Preserved o r.state) :
    (offers.map (fun r => h r.packet)).take (indices.map f).length =
      (indices.map f).take offers.length := by
  simpa only [List.length_map] using
    tape.predicts_common_prefix (cat.predicts reads) (walk_zero_seek order) frames

#print axioms NativeOfferTape.predicts_common_prefix
#print axioms walk_zero_seek
#print axioms NativeOfferTape.catalog_common_prefix

end Alias29.U2752.LogHeap.Logical.Traverse
