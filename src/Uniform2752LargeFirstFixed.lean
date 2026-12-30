import Uniform2752LargeFirstTimeline
import Uniform2752LargeFirstTotals

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset Contacts Paths Batch Contacts.Sieve.Large Contacts.Sieve.Small
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

instance : Fintype Timeline :=
  Fintype.ofEquiv ((Fin 12 → Fin 34 × Fin 8) × (Fin 11 → Fin 15))
    ⟨fun z => ⟨z.1,z.2⟩,fun t => (t.state,t.arrivals),fun _ => rfl,fun _ => rfl⟩

theorem avg_label {A I : Type} [Fintype A] [Fintype I] (p : A → I → ℚ) :
    avg (fun x => ∑ i, p x i) = ∑ i, avg (fun x => p x i) := by
  unfold avg
  rw [sum_comm,sum_div]

theorem split_avg {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
    (code : A → B → I) (good : I → Prop) (on : A → B → Prop)
    [DecidableEq I] [DecidablePred good] [∀ a b, Decidable (on a b)]
    (pay : A → B → ℚ) (legal : ∀ a b, on a b → good (code a b)) :
    (avg fun a => avg fun b => if on a b then pay a b else 0) =
      ∑ i ∈ univ.filter good, avg fun a => avg fun b =>
        if on a b ∧ code a b = i then pay a b else 0 := by
  let f := fun a b i => if on a b ∧ code a b = i then pay a b else 0
  have all : (avg fun a => avg fun b => if on a b then pay a b else 0) =
      ∑ i, avg fun a => avg fun b => f a b i := by
    rw [← avg_label (fun a i => avg fun b => f a b i)]
    refine congrArg avg (funext fun a => ?_)
    rw [← avg_label (f a)]
    refine congrArg avg (funext fun b => ?_)
    by_cases h : on a b <;> simp [f,h]
  rw [all]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro i hi bad
  have off (a : A) (b : B) : ¬ (on a b ∧ code a b = i) :=
    fun h => bad (mem_filter.mpr ⟨hi,h.2 ▸ legal a b h.1⟩)
  simp [avg,off]

def admissible (k : Fin 3) (q e : ℕ) (t : Timeline) :=
  (t.state 0).2 = 0 ∧
    MiddleBand.bracket (MiddleBand.endpoints false (fourth k q)) (univ.sup (t.adjust k)) e

variable {q : ℕ}

attribute [local irreducible] avg Finset.univ
local instance : DecidableEq Timeline := fun _ _ => Classical.propDecidable _

def fixedValue (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool) (t : Timeline) : ℚ :=
  avg fun a : Bucket q => avg fun r : Ticket =>
    if (prefixOK k j a r ∧ MiddleBand.atPeak k false (fourth k q) e a r) ∧ tapeRecord k a r j = t
    then selected P k j b a r else 0

theorem split_value (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool) :
    value P k e j b = ∑ t ∈ univ.filter (admissible k q e), fixedValue P k e j b t := by
  refine split_avg (fun a r => tapeRecord k a r j) (admissible k q e)
    (fun a r => prefixOK k j a r ∧ MiddleBand.atPeak k false (fourth k q) e a r)
    (selected P k j b) ?_
  intro a r h
  refine ⟨rfl,?_⟩
  rw [recorded_peak k a r j h.2.1]
  exact h.2.2

#print axioms split_value
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
