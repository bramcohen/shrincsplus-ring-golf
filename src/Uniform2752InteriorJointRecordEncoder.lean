import Uniform2752InteriorJointSliceImage
import Uniform2752InteriorJointCompulsorySplit
import Uniform2752InteriorJointOrderAverage

/-! JointRecordEncoder2752. Concrete `OuterKey`, dependent `OccurrenceFiber`,
`concreteEnc`, and first-injection `concreteRecover` on `termPiece` giving
per-draw fiber multiplicity `≤ 1` for `6.2.2.10`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.Cover Contacts.Sieve.Large PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000

variable {k : Fin 3} {q : ℕ}

/-- Concrete outer fiber key for `6.2.2.10`: records the target core `R : Core k`,
the small-marker sequence `small`, the 44 ordinary slot terms `terms`, and the
per-slot extra-arrival cardinalities `extraDates`. -/
structure OuterKey (k : Fin 3) where
  core : Core k
  small : InjTuple 28 Sieve.Small.Marker
  terms : Fin 44 → OrdTerm
  extraDates : Fin 44 → Fin 15

instance (k : Fin 3) : Fintype (OuterKey k) :=
  Fintype.ofInjective
    (fun v : OuterKey k => (v.core, v.small, v.terms, v.extraDates))
    (by
      rintro ⟨c₁, s₁, t₁, e₁⟩ ⟨c₂, s₂, t₂, e₂⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl)

/-- Concrete dependent occurrence fiber `Ω v` over `v : OuterKey k`: records
the guard-tuple labels `guards` and the injective extra-arrival label tuples
`extras` matching `v.extraDates`. -/
structure OccurrenceFiber (q : ℕ) (o : Offsets) (v : OuterKey k) where
  guards : Fin o.1.val → Fin q
  extras : ∀ s : Fin 44, { f : Fin (v.extraDates s).val → Fin q // Function.Injective f }

instance (q : ℕ) (o : Offsets) (v : OuterKey k) : Fintype (OccurrenceFiber q o v) :=
  Fintype.ofInjective
    (fun x : OccurrenceFiber q o v => (x.guards, x.extras))
    (by
      rintro ⟨g₁, e₁⟩ ⟨g₂, e₂⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl)

/-- Concrete record encoder `enc` on `RosterFor q u o × TermIndex q`. -/
def concreteEnc (k : Fin 3) (q : ℕ) (u : Trace11) (o : Offsets)
    (a : Bucket q) (r : Ticket) (i : RosterFor q u o × TermIndex q) :
    Σ v : OuterKey k, OccurrenceFiber q o v :=
  let v : OuterKey k :=
    ⟨(splitAll k q (a, r)).1.2.1, i.2.1, i.2.2.1, fun s => (i.2.2.2 s).1⟩
  ⟨v, ⟨fun g => i.1 (.inr g), fun s => (i.2.2.2 s).2⟩⟩

/-- Concrete first-injection recovery: equal `concreteEnc` outputs uniquely
recover `i.2 : TermIndex q` and all guard labels `i.1 (.inr g)`. -/
theorem concreteRecover (k : Fin 3) (q : ℕ) (u : Trace11) (o : Offsets)
    (a : Bucket q) (r : Ticket) (i j : RosterFor q u o × TermIndex q)
    (eq : concreteEnc k q u o a r i = concreteEnc k q u o a r j) :
    i.2 = j.2 ∧ ∀ g, i.1 (.inr g) = j.1 (.inr g) := by
  unfold concreteEnc at eq
  have hv : (⟨(splitAll k q (a, r)).1.2.1, i.2.1, i.2.2.1, fun s => (i.2.2.2 s).1⟩ : OuterKey k) =
      ⟨(splitAll k q (a, r)).1.2.1, j.2.1, j.2.2.1, fun s => (j.2.2.2 s).1⟩ :=
    congrArg Sigma.fst eq
  have hs : i.2.1 = j.2.1 := congrArg OuterKey.small hv
  have ht : i.2.2.1 = j.2.2.1 := congrArg OuterKey.terms hv
  have he1 : (fun s => (i.2.2.2 s).1) = (fun s => (j.2.2.2 s).1) :=
    congrArg OuterKey.extraDates hv
  have hfib : HEq
      (OccurrenceFiber.mk (v := ⟨(splitAll k q (a, r)).1.2.1, i.2.1, i.2.2.1, fun s => (i.2.2.2 s).1⟩)
        (fun g => i.1 (.inr g)) (fun s => (i.2.2.2 s).2))
      (OccurrenceFiber.mk (v := ⟨(splitAll k q (a, r)).1.2.1, j.2.1, j.2.2.1, fun s => (j.2.2.2 s).1⟩)
        (fun g => j.1 (.inr g)) (fun s => (j.2.2.2 s).2)) :=
    Sigma.mk.inj_iff.mp eq |>.2
  have hguards : (fun g => i.1 (.inr g)) = (fun g => j.1 (.inr g)) := by
    have hproj : ∀ {v₁ v₂ : OuterKey k} (x₁ : OccurrenceFiber q o v₁) (x₂ : OccurrenceFiber q o v₂),
        v₁ = v₂ → HEq x₁ x₂ → x₁.guards = x₂.guards := by
      rintro v₁ _ x₁ x₂ rfl h
      exact congrArg OccurrenceFiber.guards (eq_of_heq h)
    exact hproj _ _ hv hfib
  have hextras : i.2.2.2 = j.2.2.2 := by
    have hproj : ∀ {v₁ v₂ : OuterKey k} (x₁ : OccurrenceFiber q o v₁) (x₂ : OccurrenceFiber q o v₂),
        v₁ = v₂ → HEq x₁ x₂ →
        ∀ s, (⟨v₁.extraDates s, x₁.extras s⟩ : InjTuple 14 (Fin q)) = ⟨v₂.extraDates s, x₂.extras s⟩ := by
      rintro v₁ _ x₁ x₂ rfl h s
      rw [eq_of_heq h]
    funext s
    exact hproj _ _ hv hfib s
  refine ⟨Prod.ext hs (Prod.ext ht hextras), fun g => congrFun hguards g⟩

/-- General outer-fiber encoder interface (instantiated concretely by `concreteEncoder`). -/
structure FiberEncoder (k : Fin 3) {q : ℕ} (lo : 4 ≤ q) (hi : q ≤ 28)
    (menu : Finset Arc → ℕ) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (t : Columns (finalState u).2.2.1.val z.2) where
  B : Type
  [finB : Fintype B]
  Ω : B → Type
  [finΩ : ∀ v, Fintype (Ω v)]
  enc : Bucket q → Ticket → (RosterFor q u z.2 × TermIndex q) → Σ v, Ω v
  recover : ∀ a r i j,
    termPiece k lo hi menu c u z t a r i ≠ 0 →
    termPiece k lo hi menu c u z t a r j ≠ 0 →
    enc a r i = enc a r j →
      i.2 = j.2 ∧ ∀ v, i.1 (.inr v) = j.1 (.inr v)

attribute [instance] FiberEncoder.finB FiberEncoder.finΩ

/-- Concrete `FiberEncoder` instance on `termPiece` using `OuterKey`, `OccurrenceFiber`,
`concreteEnc`, and `concreteRecover`. -/
def concreteEncoder (k : Fin 3) {q : ℕ} (lo : 4 ≤ q) (hi : q ≤ 28)
    (menu : Finset Arc → ℕ) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (t : Columns (finalState u).2.2.1.val z.2) :
    FiberEncoder k lo hi menu c u z t where
  B := OuterKey k
  Ω := OccurrenceFiber q z.2
  enc := concreteEnc k q u z.2
  recover a r i j _ _ eq := concreteRecover k q u z.2 a r i j eq

namespace FiberEncoder
variable {lo : 4 ≤ q} {hi : q ≤ 28} {menu : Finset Arc → ℕ}
  {c : Case} {u : Trace11} {z : Finset (Fin q) × Offsets}
  {t : Columns (finalState u).2.2.1.val z.2}
  (E : FiberEncoder k lo hi menu c u z t)

local notation "S" => fromTickets k q lo hi menu
local notation "piece" => termPiece k lo hi menu c u z t

/-- First-injection support: per-draw fiber multiplicity `≤ 1`. -/
theorem support (x : Σ v, E.Ω v) (a : Bucket q) (r : Ticket)
    (nz : groupDraw E.enc piece x a r ≠ 0) :
    ∃ i, E.enc a r i = x ∧ piece a r i ≠ 0 ∧ groupDraw E.enc piece x a r = piece a r i :=
  recordSupport k lo hi menu c u z t E.enc E.recover x a r nz

/-- Draws with initial center set different from `z.1` have zero grouped weight. -/
theorem initialOff (x : Σ v, E.Ω v) (a : Bucket q) (r : Ticket)
    (off : centersAt k a r 0 ≠ z.1) :
    groupDraw E.enc piece x a r = 0 := by
  by_contra nz
  obtain ⟨i, _, hi, _⟩ := E.support x a r nz
  have zero : forcedDraw S c u z t i.1 a r = 0 := forcedInitial S c u z t i.1 a r off
  exact hi (by simp [termPiece, zero])

/-- Slice-sum reduction: bounding each outer fiber's inner sum by `cost v`
bounds the full roster sum `∑ f, startMean k z.1 (forcedDraw S c u z t f)`. -/
theorem sum_le (cost : E.B → ℚ)
    (pay : ∀ v, (∑ x : E.Ω v, startMean k z.1 (groupDraw E.enc piece ⟨v, x⟩)) ≤ cost v) :
    (∑ f, startMean k z.1 (forcedDraw S c u z t f)) ≤ ∑ v, cost v :=
  sliceImage k lo hi menu c u z t E.enc cost pay

end FiberEncoder

/-- On any draw `(a, r)` with nonzero `concreteEncoder` grouped weight at `⟨v, x⟩`,
the target core `(splitAll k q (a, r)).1.2.1` equals `v.core`. -/
theorem concreteEncoder_core {lo : 4 ≤ q} {hi : q ≤ 28} {menu : Finset Arc → ℕ}
    {c : Case} {u : Trace11} {z : Finset (Fin q) × Offsets}
    {t : Columns (finalState u).2.2.1.val z.2}
    (v : OuterKey k) (x : OccurrenceFiber q z.2 v) (a : Bucket q) (r : Ticket)
    (nz : groupDraw (concreteEnc k q u z.2) (termPiece k lo hi menu c u z t) ⟨v, x⟩ a r ≠ 0) :
    (splitAll k q (a, r)).1.2.1 = v.core := by
  obtain ⟨i, hEnc, _, _⟩ :=
    (concreteEncoder k lo hi menu c u z t).support ⟨v, x⟩ a r nz
  exact congrArg (fun p => p.1.core) hEnc

/-- Block-level dated extra-arrival order average wrapper around `orderAverage`. -/
theorem blockExtraOrderAverage {A : Type} [Fintype A] [DecidableEq A]
    (E : Fin 4 → Finset A) {n m : ℕ}
    (bound : ∀ i, (E i).card ≤ n)
    (size : Fintype.card (Bands.Arrival.DatedOrders.Tagged E) = m)
    (H : (Fin 4 → InjTuple n A) → ℚ)
    (F : (Fin m ≃ Bands.Arrival.DatedOrders.Tagged E) → ℚ)
    (same : ∀ d : Fin m → Fin 4, ∀ h : Bands.Arrival.DatedOrders.correct d
      (Bands.Arrival.DatedOrders.dateOf E), ∀ p,
      F (Bands.Arrival.DatedOrders.assembleBy (Bands.Arrival.DatedOrders.stable E d h p)) =
        H (fun i => Bands.Arrival.DatedOrders.listTuple (E i) (bound i) (p i))) :
    (∑ x, (∏ i, Bands.Arrival.DatedOrders.orderMass (E i) (x i)) * H x) =
      (∑ e, F e) / (m.factorial : ℚ) :=
  Bands.Arrival.DatedOrders.orderAverage E bound size H F same

#print axioms concreteRecover
#print axioms concreteEncoder
#print axioms concreteEncoder_core
#print axioms FiberEncoder.support
#print axioms FiberEncoder.initialOff
#print axioms FiberEncoder.sum_le
#print axioms blockExtraOrderAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
