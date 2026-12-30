import Uniform2752InteriorParamBook
import Uniform2752InteriorFoldGuardMask

/-! Physical family at a load. See InteriorSeeded2752 and InteriorJointClosure2752 §2. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Paths Batch Contacts.Cover Contacts.Sieve.Large
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

variable {k : Fin 3} {q : ℕ}

def failureDate (k : Fin 3) (a : Bucket q) (r : Ticket) : Fin 28 :=
  ⟨deepDate k a r, by
    by_cases e : interiorD k q a r
    · exact Nat.lt_succ_of_le (deepDate_spec k a r e).2.1
    · simp [deepDate,e]⟩

def unresolved (k : Fin 3) (a : Bucket q) (r : Ticket) (t : ℕ) : Bool :=
  decide (Unres (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) t)

def physicalMask (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 11) : Fin 16 :=
  let u := fun i => unresolved k a r (4*b.val+i)
  ⟨GuardMask.bits (u 0) (u 1) (u 2) (u 3),GuardMask.bits_lt _ _ _ _⟩

theorem physicalBit (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 11) (i : Fin 4) :
    (physicalMask k a r b).val.testBit i.val = unresolved k a r (4*b.val+i.val) := by
  unfold physicalMask
  dsimp only
  rw [GuardMask.testBit_bits]
  fin_cases i <;> rfl

theorem failureBit {a : Bucket q} {r : Ticket} (e : interiorD k q a r) :
    let j := (failureDate k a r).val
    ∀ b : Fin 11, b.val = j/4 → (physicalMask k a r b).val.testBit (j%4) = true := by
  intro j b hb
  have u := physicalBit k a r b ⟨j%4,by omega⟩
  change (physicalMask k a r b).val.testBit (j%4) = unresolved k a r (4*b.val+j%4) at u
  rw [u,show 4*b.val+j%4 = j by omega]
  exact decide_eq_true (unres_at_first _ _ _ _ _ (deepDate_spec k a r e).2.2.2)

def noLabels {m : ℕ} {α : Type} [DecidableEq α] [Fintype α] : InjTuple m α :=
  ⟨⟨0,Nat.zero_lt_succ m⟩,Fin.elim0,fun i => Fin.elim0 i⟩

structure Placement (q : ℕ) where
  free : Option (Fin 44)
  nearCase : Fin 11
  forced : Option (Fin 44 × Fin q)
  reverse : Fin 44 → Bool
  witness : Choice q → ReqSite → Option (Fin q)

def onTape (k : Fin 3) (a : Bucket q) (r : Ticket) (L : Placement q)
    (menu : Finset Arc → ℕ) : Recipe k q :=
  let j := failureDate k a r
  let A := thinned k a r j.val
  let budget := firstBudget q A
  { raw := ⟨j,decide (ordered A ∈ triples),∅,fun _ => 0,fun _ => 0,
      physicalMask k a r,fun _ => noLabels,L.forced,A,noLabels,L.nearCase,
      fun _ => .unit,fun _ => none,noLabels⟩
    wit := L.witness
    firstFrame := Near.frame (Event.path k r) j.val
    knownCap := Wave.Books.capsOf q
    budget := budget
    length := clipped budget (menu A)
    slot := bookSlot q (Event.path k r) j.val L.free L.reverse }

theorem tapeFacts (lo : 4 ≤ q) (hi : q ≤ 28) (ok : CompleteAt q)
    {a : Bucket q} {r : Ticket} (e : interiorD k q a r)
    (L : Placement q) (menu : Finset Arc → ℕ) : (onTape k a r L menu).Facts a r := by
  obtain ⟨one,_,deep⟩ := deepDate_spec k a r e
  refine ⟨deep,?_,?_,?_⟩
  · change (if decide (ordered (thinned k a r (deepDate k a r)) ∈ triples)
      then 5-k.val else 1) ≤ deepDate k a r
    split
    · rename_i triple
      exact firstLimit (minimal_exists (firstPool k a r (deepDate k a r))).choose_spec.1
        (of_decide_eq_true triple)
    · exact one
  · intro _
    exact bookFirst lo hi deep rfl rfl rfl rfl ⟨menu (thinned k a r (deepDate k a r)),rfl⟩
  · exact bookSlotFacts lo hi ok deep L.free L.reverse rfl

def tapeSource (k : Fin 3) (lo : 4 ≤ q) (hi : q ≤ 28) (ok : CompleteAt q)
    (place : Bucket q → Ticket → Placement q)
    (menu : Finset Arc → ℕ) : Source k q where
  size := hi
  get a r := onTape k a r (place a r) menu
  facts a r e _ := tapeFacts lo hi ok e (place a r) menu

#print axioms physicalBit
#print axioms failureBit
#print axioms tapeFacts
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
