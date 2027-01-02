import SignLogCapMomentPendingRecordBudgets2752
import SignLogCapMomentNativeOfferPrediction2752
import SignLogCapMomentTreeDemandClock2752

/-! Nonroot budgets on the catalogue-guided physical offer tape.
See docs/reduction/SharedCatalogueRecordBudget2752.md. -/

namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
open Uniform2752.GiveUp.LogRows.Orders (Label Index pack pack_injective)
open ShrincsGolfCandidate.Match (disc disc_nodup)
open Upper (Catalog Line Walk line counter agrees internal_case)
open LogCap.Price (demand_ordinal_lt priced_supplier_room)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

/-- A supplied draw cutoff at every internal node and its two child budgets. -/
structure CatalogueClock (l : Layer) (M : ℕ → List Label) (B cut : ℕ → ℕ) : Prop where
  supply : ∀ j, 1 ≤ j → j < count l/2 → B j ≤ ((line l M j).past (cut j)).length
  left : ∀ j, 1 ≤ j → j < count l/2 → (cut j+1)/2 ≤ B (2*j)
  right : ∀ j, 1 ≤ j → j < count l/2 → cut j/2 ≤ B (2*j+1)

private theorem root_keys_distinct {l : Layer} {I : Inputs} {h : Hash} {M : ℕ → List Label}
    (cat : Catalog l I h M) : ((line l M 1).allPairs.map pack).Nodup := by
  have four := count_four l
  change ((disc (agrees (LogHeap.modulus l 1)) (M 2) (M 3) (line l M 1).limit).map pack).Nodup
  exact (disc_nodup _ _ _ (cat.distinct 2 (by decide) (by omega))
    (cat.distinct 3 (by decide) (by omega)) _).map pack_injective

private theorem catalogue_budget_step {l : Layer} {I : Inputs} {h : Hash} {M : ℕ → List Label}
    {B cut : ℕ → ℕ} {c : Config} {s : MachineState} {x : Index} {xs : List Index}
    (cat : Catalog l I h M) (clock : CatalogueClock l M B cut)
    (early : x ∈ ((line l M 1).allPairs.map pack).take (B 1))
    (live : Live l I c s) (go : c.phase ≠ .stopped)
    (inv : RecordBudget B c ∧ Walk l M c (x::xs)) :
    RecordBudget B (succ l I h c) ∧ Walk l M (succ l I h c) (x::xs) := by
  obtain ⟨budget,walk⟩ := inv
  refine ⟨budget.step live ?_,cat.step c s x xs live go walk⟩
  intro seek dispatch
  obtain ⟨H,ph,L⟩ := c
  change ph = .seek at seek
  subst ph
  have at0 : AtSeek l I H s := live.1.1
  have lo := at0.active.1
  have hi := internal_case (.inl dispatch)
  obtain ⟨n,board,_,wanted⟩ := walk
  have needed : counter H n 0 H.active < B H.active := by
    by_cases root : H.active = 1
    · rw [counter,if_pos root,root]
      exact demand_ordinal_lt (root_keys_distinct cat) wanted early
    · have two : 2 ≤ H.active := by omega
      have strict := budget.2 H.active (UpPath.self H.active) two
      simpa only [counter,if_neg root,if_neg (show H.active ≠ 0 by omega),Nat.add_zero] using strict
  exact priced_supplier_room board live.1.2.2 lo hi (descend_facts dispatch).1 needed
    (clock.supply _ lo hi) (clock.left _ lo hi) (clock.right _ lo hi)

theorem NativeOfferRound.catalogue_budget {l : Layer} {I : Inputs} {h : Hash} {H : Heap}
    {M : ℕ → List Label} {B cut : ℕ → ℕ} {x : Index} {xs : List Index}
    (round : NativeOfferRound l I h H) (cat : Catalog l I h M) (clock : CatalogueClock l M B cut)
    (budget : RecordBudget B ⟨H,.seek,L₀⟩) (start : Walk l M ⟨H,.seek,L₀⟩ (x::xs))
    (early : x ∈ ((line l M 1).allPairs.map pack).take (B 1)) :
    FrameRecordsWithin B round.offer.heap ∧ Walk l M ⟨round.offer.heap,.seek,L₀⟩ xs := by
  let c : Config := ⟨H,.seek,L₀⟩
  let P := detPhases (I := I) (h := h) (Offer := RootHit l I) (books_true l) (fun _ _ r => r)
  have init : P.Real c round.start := ⟨⟨round.seek,trivial,round.shape⟩,fun no => by cases no⟩
  have bound := (P.reach (fun q => RecordBudget B q ∧ Walk l M q (x::xs))
    (fun _ _ live go inv => catalogue_budget_step cat clock early live go inv)
    init ⟨budget,start⟩ round.stop.early round.n le_rfl).1
  have next := bound.2.emit round.stop.done
  exact ⟨bound.1.1,next.2.1⟩

/-- Every actual offer heap fits the supplied catalogue clock. -/
theorem NativeOfferTape.catalogue_budget {l : Layer} {I : Inputs} {h : Hash} {H : Heap}
    {M : ℕ → List Label} {B cut : ℕ → ℕ} {qs : List Query} {offers : List (NativeOffer l I)}
    {indices : List Index} (tape : NativeOfferTape l I h H qs offers)
    (cat : Catalog l I h M) (clock : CatalogueClock l M B cut)
    (budget : RecordBudget B ⟨H,.seek,L₀⟩) (start : Walk l M ⟨H,.seek,L₀⟩ indices)
    (early : ∀ x ∈ indices, x ∈ ((line l M 1).allPairs.map pack).take (B 1))
    (enough : offers.length ≤ indices.length) :
    ∀ o ∈ offers, FrameRecordsWithin B o.heap := by
  induction tape generalizing indices with
  | miss => simp
  | final round =>
    cases indices with
    | nil => simp at enough
    | cons x xs =>
      have step := round.catalogue_budget cat clock budget start (early x (by simp))
      intro o found
      rw [List.mem_singleton.mp found]
      exact step.1
  | @more H round rs tail no rest ih =>
    cases indices with
    | nil => simp at enough
    | cons x xs =>
      obtain ⟨records,next⟩ := round.catalogue_budget cat clock budget start (early x (by simp))
      have resumed := record_budget_restart records round.hit.act
      have tailEnough : tail.length ≤ xs.length := Nat.le_of_succ_le_succ enough
      intro o found
      rcases List.mem_cons.mp found with rfl | later
      · exact records
      · exact ih resumed next (fun k found => early k (List.mem_cons_of_mem _ found)) tailEnough o later

/-- Ordinary search charges the final record budget plus the actual offer count. -/
theorem NativeOfferTape.catalogue_search_bill {l : Layer} {I : Inputs} {h : Hash}
    {B cut : ℕ → ℕ} {M : ℕ → List Label} {qs : List Query} {offers : List (NativeOffer l I)}
    {indices : List Index} {carry : ℕ} {tag : Option Heap}
    (tape : NativeOfferTape l I h H₀ qs offers) (cat : Catalog l I h M) (clock : CatalogueClock l M B cut)
    (order : indices <+: (line l M 1).allPairs.map pack)
    (early : ∀ x ∈ indices, x ∈ ((line l M 1).allPairs.map pack).take (B 1))
    (enough : offers.length ≤ indices.length)
    (statuses : NativeOfferStatuses l I h carry tag offers) (success : tag.isSome = true)
    (fixed : ∀ o ∈ offers, (o.state.getMem 0x18f0).toNat = carry) :
    qs.length ≤ (∑ j ∈ Finset.Ico 2 (count l), frameQueryWeight l j * B j) + offers.length := by
  obtain ⟨last,found,_,bill⟩ := tape.accepted_query_count statuses success fixed
  have bounded := tape.catalogue_budget cat clock (record_budget_empty B) (walk_zero_seek order) early enough last found
  rw [storedQueryCount_empty,Nat.zero_add] at bill
  rw [bill,storedQueryCount]
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro j mem
  exact Nat.mul_le_mul_left _ (bounded j (Finset.mem_Ico.mp mem).1)

#print axioms NativeOfferRound.catalogue_budget
#print axioms NativeOfferTape.catalogue_budget
#print axioms NativeOfferTape.catalogue_search_bill

end Alias29.U2752.LogHeap.Logical.Traverse
