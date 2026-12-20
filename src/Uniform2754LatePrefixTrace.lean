import Uniform2754LatePrefixRankTicket

/-!
A family of traces priced from route data. To cover overlapping events it
suffices that each event containing a sample admits a trace with the right
label, and that its label identifies that event within the sample.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open RankMask Finset Contacts
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- A finite weighted cover, allowing the trace chosen to depend on the sample. -/
theorem traceBound {H A L : Type} (events : Finset H) (traces : Finset A)
    (label : H → L) (decode : A → L) (cost : H → ℚ) (charge : A → ℚ)
    (unique : ∀ h ∈ events, ∀ h' ∈ events, label h = label h' → h = h')
    (positive : ∀ a ∈ traces, 0 ≤ charge a)
    (cover : ∀ h ∈ events, ∃ a ∈ traces, decode a = label h ∧ cost h ≤ charge a) :
    ∑ h ∈ events, cost h ≤ ∑ a ∈ traces, charge a := by
  let _ : DecidableEq A := Classical.typeDecidableEq A
  choose pick spec using fun h : ↥events => cover h.val h.property
  have inj : Set.InjOn pick ↑events.attach := by
    intro h _ h' _ eq
    apply Subtype.ext
    exact unique _ h.property _ h'.property
      ((spec h).2.1.symm.trans ((congrArg decode eq).trans (spec h').2.1))
  have sub : events.attach.image pick ⊆ traces := by
    intro a ha
    obtain ⟨h, _, rfl⟩ := mem_image.mp ha
    exact (spec h).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun a ha _ => positive a ha))
  rw [sum_image inj, ←sum_attach events cost]
  exact sum_le_sum fun h _ => (spec h).2.2

variable {I A L : Type} [Fintype I] [DecidableEq I]

/-- The test masks and fee may use route information only. -/
structure TraceQuote (I L : Type) where
  label : L
  tests : Tests I
  fee : ℚ

def TraceQuote.pay (q : TraceQuote I L) (x : Ticket) (y : I → Ticket) : ℚ :=
  q.fee * Masks.ind (q.tests.ok (vectorOf x) (vectorOf ∘ y))

def TraceQuote.price (q : TraceQuote I L) : ℚ := q.fee * q.tests.cost

abbrev RouteQuote (I L : Type) := RawRoute → (I → RawRoute) → TraceQuote I L

def traceTotal (s : Finset A) (q : A → RouteQuote I L) :=
  avg (fun r => avg (fun u => ∑ a ∈ s, (q a r u).price))

theorem avgFinset {X : Type} [Fintype X] (s : Finset A) (f : X → A → ℚ) :
    avg (fun x => ∑ a ∈ s, f x a) = ∑ a ∈ s, avg (fun x => f x a) := by
  unfold avg
  rw [←sum_div, sum_comm]

theorem traceAverage (s : Finset A) (q : A → RouteQuote I L) :
    avg (fun x : Ticket => avg (fun y : I → Ticket =>
      ∑ a ∈ s, (q a x.1 (fun i => (y i).1)).pay x y)) = traceTotal s q := by
  unfold traceTotal
  simp_rw [avgFinset]
  refine sum_congr rfl fun a _ => ?_
  exact ticketPrice (fun r u => (q a r u).tests) (fun r u => (q a r u).fee)

#print axioms traceBound
#print axioms traceAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
