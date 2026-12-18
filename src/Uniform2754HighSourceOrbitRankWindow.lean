import Uniform2754HighSourceOrbitRankMix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
variable {X : Type} [Fintype X]
structure Digits (X : Type) [Fintype X] where
  wt : X → ℚ
  ok : ∀ x,0 ≤ wt x
  norm : ∑ x, wt x = 1
  send : X → Fin 4 → Prop

namespace Digits
variable (D : Digits X)
def quiet (a b : ℕ) (A : WordMask) (x : X) :=
   ∀ i∈A,a ≤ i.val → i.val < b → ¬D.send x i
def test (a b : ℕ) (A : WordMask) := ∑ x,D.wt x*Masks.ind (D.quiet a b A x)
def segment (a b : ℕ) (V : WordMask) (live : Bool) : RankLaw X where
  mass := D.wt
  ok := D.ok
  miss := fun x => univ.filter (fun i => i∉V ∧ (a ≤ i.val → i.val < b → ¬D.send x i))
  live := fun _ => live

theorem window (a b : ℕ) (V A : WordMask) (w v : Bool) :
    (D.segment a b V w).rate A v =
      if v=w ∧ Disjoint A V then D.test a b A else 0 := by
  have law (x : X) : (v=true ↔ (D.segment a b V w).live x=true) ∧
      A⊆(D.segment a b V w).miss x ↔ (v=w ∧ Disjoint A V) ∧ D.quiet a b A x := by
    have same : (v=true ↔ (D.segment a b V w).live x=true) ↔ v=w := by
      cases v <;> cases w <;> simp [segment]
    rw [same,disjoint_left]
    constructor
    · rintro ⟨e,h⟩
      exact ⟨⟨e,fun _ hi => (mem_filter.mp (h hi)).2.1⟩,
        fun _ hi => (mem_filter.mp (h hi)).2.2⟩
    rintro ⟨⟨e,h⟩,q⟩
    exact ⟨e,fun _ hi => mem_filter.mpr ⟨mem_univ _,h hi,q _ hi⟩⟩
  simp only [rate,law]
  by_cases e : v=w ∧ Disjoint A V <;> simp [segment,test,Masks.ind,e]

theorem emptyTest (a : ℕ) (A : WordMask) : D.test a a A = 1 := by
  have e (x : X) : D.quiet a a A x := fun _ _ h k => False.elim ((not_lt_of_ge h) k)
  simpa [test,Masks.ind,e] using D.norm
#print axioms window
#print axioms emptyTest
end Digits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
