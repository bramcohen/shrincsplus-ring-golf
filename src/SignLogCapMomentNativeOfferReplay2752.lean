import SignLogHeapTwoHash2752
import SignLogLowerReturnLoop2752

/-! Replay the installed logical offer tape on agreement with its actual calls.
See docs/reduction/SharedHTOfferTapeReplay2752.md. -/

namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (parent)
open Signer.Scan.Stores.UpperOffer (query)
open Signer.Scan.Offers (screenedRootOffer)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

variable {l : Layer} {I : Inputs} {h f : Hash}

/-- A second hash agreeing on the original trail follows that trail. -/
theorem trail_replay (c : Config) (n : ℕ)
    (agree : ∀ q ∈ trail l I h c n, f q = h q) :
    (succ l I f)^[n] c = (succ l I h)^[n] c ∧ trail l I f c n = trail l I h c n := by
  induction n generalizing c with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have head := step_congr (l := l) (I := I) (h₁ := h) (h₂ := f) c
      (fun q used _ => (agree q (List.mem_append_left _ used)).symm)
    have tail := ih (succ l I h c) (fun q used => agree q (List.mem_append_right _ used))
    constructor
    · rw [Function.iterate_succ_apply,Function.iterate_succ_apply,← head.2]
      exact tail.1
    · simp only [trail]
      rw [← head.1,← head.2,tail.2]

theorem SeekStop.replay {Inv : Heap → Ledger → Prop} {c : Config} {n : ℕ}
    (stop : SeekStop l I h Inv c n) (agree : ∀ q ∈ trail l I h c n, f q = h q) :
    SeekStop l I f Inv c n := by
  have last := trail_replay c n agree
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [last.1] using stop.done
  · intro j before
    have shorter : ∀ q ∈ trail l I h c j, f q = h q := by
      intro q used
      apply agree
      rw [show n = j+(n-j) by omega,trail_add]
      exact List.mem_append_left _ used
    rw [(trail_replay c j shorter).1]
    exact stop.early j before
  · simpa only [last.1] using stop.kept
  · simpa only [last.1] using stop.links
  · simpa only [last.2] using stop.rows
  · simpa only [last.2] using stop.length
  · simpa only [last.1,last.2] using stop.space
  · simpa only [last.1] using stop.cost

private theorem native_offer_eq {a b : NativeOffer l I}
    (heap : a.heap = b.heap) (state : a.state = b.state) : a = b := by
  cases a
  cases b
  cases heap
  cases state
  rfl

theorem NativeOfferRound.replay {H : Heap} (round : NativeOfferRound l I h H)
    (agree : ∀ q ∈ round.reads, f q = h q) :
    ∃ next : NativeOfferRound l I f H, next.offer = round.offer ∧ next.reads = round.reads := by
  have search : ∀ q ∈ trail l I h ⟨H,.seek,L₀⟩ round.n, f q = h q :=
    fun q used => agree q (List.mem_append_left _ used)
  have last := trail_replay ⟨H,.seek,L₀⟩ round.n search
  let next : NativeOfferRound l I f H :=
    ⟨round.start,round.seek,round.shape,round.n,round.stop.replay search,round.state,
      by rw [last.1]; exact round.hit⟩
  have offer : next.offer = round.offer :=
    native_offer_eq (congrArg Config.H last.1) rfl
  refine ⟨next,offer,?_⟩
  change trail l I f ⟨H,.seek,L₀⟩ round.n ++ [next.offer.packet] =
    trail l I h ⟨H,.seek,L₀⟩ round.n ++ [round.offer.packet]
  rw [offer,last.2]

private theorem screened_offer_replay (offer : NativeOffer l I) (carry : ℕ)
    (agree : f offer.packet = h offer.packet) :
    screenedRootOffer l f carry offer.state = screenedRootOffer l h carry offer.state := by
  unfold screenedRootOffer
  rw [show f (query (parent l) offer.state) = h (query (parent l) offer.state) from agree]

theorem NativeOfferTape.replay {H : Heap} {qs : List Query} {offers : List (NativeOffer l I)}
    (tape : NativeOfferTape l I h H qs offers) (agree : ∀ q ∈ qs, f q = h q) :
    NativeOfferTape l I f H qs offers := by
  induction tape with
  | @miss H s n seek shape stop missed =>
    have same := trail_replay ⟨H,.seek,L₀⟩ n agree
    have missAgain : ((succ l I f)^[n] ⟨H,.seek,L₀⟩).H.active ≠ 1 := by
      rw [same.1]
      exact missed
    rw [← same.2]
    exact .miss seek shape (stop.replay agree) missAgain
  | final round =>
    obtain ⟨next,offer,reads⟩ := round.replay agree
    simpa only [offer,reads] using (NativeOfferTape.final next)
  | more round decline rest ih =>
    have first : ∀ q ∈ round.reads, f q = h q :=
      fun q used => agree q (List.mem_append_left _ used)
    obtain ⟨next,offer,reads⟩ := round.replay first
    have offerAgree := first round.offer.packet (List.mem_append_right _ (by simp))
    have screened : screenedRootOffer l f (next.state.getMem 0x18f0).toNat next.state = false := by
      change screenedRootOffer l f (next.offer.state.getMem 0x18f0).toNat next.offer.state = false
      rw [offer,screened_offer_replay round.offer _ offerAgree]
      exact decline
    have later := ih (fun q used => agree q (List.mem_append_right _ used))
    rw [← offer] at later
    simpa only [reads,offer] using (NativeOfferTape.more next screened later)

theorem NativeOfferTape.offer_mem_calls {H : Heap} {qs : List Query} {offers : List (NativeOffer l I)}
    (tape : NativeOfferTape l I h H qs offers) {offer : NativeOffer l I} (used : offer ∈ offers) :
    offer.packet ∈ qs := by
  induction tape with
  | miss => cases used
  | final round =>
    rw [List.mem_singleton.mp used]
    exact List.mem_append_right _ (by simp)
  | more round decline rest ih =>
    rcases List.mem_cons.mp used with eq | later
    · rw [eq]
      exact List.mem_append_left _ (List.mem_append_right _ (by simp))
    · exact List.mem_append_right _ (ih later)

theorem NativeOfferStatuses.replay {carry : ℕ} {tag : Option Heap} {offers : List (NativeOffer l I)}
    (statuses : NativeOfferStatuses l I h carry tag offers)
    (agree : ∀ o ∈ offers, f o.packet = h o.packet) :
    NativeOfferStatuses l I f carry tag offers := by
  induction statuses with
  | miss => exact .miss
  | terminalMiss o => exact .terminalMiss o
  | terminalPass o heap pass =>
    apply NativeOfferStatuses.terminalPass
    rwa [screened_offer_replay o carry (agree o (by simp))]
  | resume o decline later ih =>
    refine .resume o ?_ (ih (fun a used => agree a (List.mem_cons_of_mem _ used)))
    rwa [screened_offer_replay o carry (agree o (by simp))]

#print axioms NativeOfferTape.replay
#print axioms NativeOfferStatuses.replay
end Alias29.U2752.LogHeap.Logical.Traverse
