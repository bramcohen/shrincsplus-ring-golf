import Uniform2752PackedFull
import Uniform2752CoverOtherLow
import Uniform2752FullJoinFacts

/-! Built in isolation before landing. Plugs `coverOfLowAllPacked` into the consumer of
`Uniform2752.JoinTails.Cover`.

Consumer on main: `Uniform2752.FreshRetry.Visit.lower :
(j : Fin 3) → JoinTails.Cover j (row j.succ).short` (FreshRetryRows), used by `Visit.le` through
`Cover.loss_le`. So `Cover` is needed for each lower tree `j`, with `fail := (row j.succ).short`
on the sample space `Ω`. `coverOfLowAllPacked` produces `Cover i fail` on `Ω = X → BitVec 256`;
the covers hypothesis it needs, and which stays in `CoverPlugSpec.covers`, is
`fail g → (∃ site, short) ∨ (∃ site, realClash) ∨ (∃ full join, realClash)`.

Not proved: that the real full joins are `FullReads` (pool, view-determined selection); the
`covers` event inclusion; `Packed` for the sites (`hp`). -/

namespace Uniform2752.LowClash
open Uniform2752.JoinTails Uniform2752.Trees ShrincsGolfCandidate.Match
set_option autoImplicit false
noncomputable section
open scoped Classical

section Plug
variable {X : Type} [Fintype X] [DecidableEq X]

/-- All remaining hypotheses for lower tree `i`. `idx` names, for each full join `f`, its entry
in `FullFacts.fulls (ht i)`; `n_eq` ties the join's child width to that entry. -/
structure CoverPlugSpec (X : Type) [Fintype X] [DecidableEq X] (i : Fin 3) (Φ : Type)
    [Fintype Φ] where
  x : (j : sites i) → Reads X i j.val.1
  rf : Φ → FullReads X
  idx : Φ → Fin (FullFacts.fulls (ht i)).length
  idx_inj : Function.Injective idx
  n_eq : ∀ f, (rf f).n = ((FullFacts.fulls (ht i))[(idx f).1]'(idx f).2).2.1
  val : (j : sites i) → (X → BitVec 256) → Fin (x j).pool.count → ℕ
  hp : ∀ j, Packed (x j) (val j)
  fval : (f : Φ) → (X → BitVec 256) → Fin (rf f).pool.count → ℕ
  hfp : ∀ f, (rf f).Packed (fval f)
  fail : (X → BitVec 256) → Prop
  covers : ∀ g, fail g → (∃ j, (x j).short g) ∨
    ((∃ j, (x j).realClash (val j) g) ∨ ∃ f, (rf f).realClash (fval f) g)

variable {i : Fin 3} {Φ : Type} [Fintype Φ]

theorem CoverPlugSpec.card_le (s : CoverPlugSpec X i Φ) : Fintype.card Φ ≤ 1023 :=
  calc Fintype.card Φ ≤ Fintype.card (Fin (FullFacts.fulls (ht i)).length) :=
        Fintype.card_le_of_injective s.idx s.idx_inj
    _ = (FullFacts.fulls (ht i)).length := Fintype.card_fin _
    _ ≤ 1023 := FullFacts.fulls_length_le i

theorem CoverPlugSpec.n_le (s : CoverPlugSpec X i Φ) (f : Φ) : (s.rf f).n ≤ 9 := by
  rw [s.n_eq f]
  exact FullFacts.fulls_n_le i _ (List.getElem_mem (s.idx f).2)

/-- The consumer's `Cover` (`FreshRetry.Visit.lower` takes this with `fail := (row j.succ).short`
once `Ω` is identified with `X → BitVec 256`). -/
def CoverPlugSpec.cover (s : CoverPlugSpec X i Φ) : Cover i s.fail :=
  coverOfLowAllPacked (i := i) s.x s.rf s.card_le s.n_le s.val s.hp s.fval s.hfp s.fail s.covers

/-- The low-clash bound the consumer reads off: `Cover.other_le`. -/
theorem CoverPlugSpec.other_le (s : CoverPlugSpec X i Φ) :
    pr s.cover.other ≤ 1 / 2 ^ 86 :=
  s.cover.other_le

end Plug

#print axioms CoverPlugSpec.card_le
#print axioms CoverPlugSpec.n_le
#print axioms CoverPlugSpec.cover
#print axioms CoverPlugSpec.other_le

end
end Uniform2752.LowClash
