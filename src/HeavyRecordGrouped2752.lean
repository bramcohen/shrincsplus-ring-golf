import HeavyRecordOrders2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

namespace Paid
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (k : Fin 3) (j : ℕ)

namespace Recovery

variable (l : Timeline) (N : Fin 5) (x : Core k)
variable (f : Setting) (B : Finset (Index k l N q)) (h : ↥B → Reference q k j l f)
  (T : Finset (↥B × Orders l f))
variable {m : ℕ} (J : Finset ↥T) (names : ↥T → Fin m → Fin q)
  {xs : List Arc} {ys : List Marker} (pos : Positions l N f xs ys m)

theorem recover (known : ∀ u ∈ B, Known k l N x u)
    (read : Decodes k j l N f B h T J names pos) (p w : ↥T)
    (hp : p ∈ J) (hw : w ∈ J) (hn : names p = names w)
    (ht : tapes k l N f B T p = tapes k l N f B T w) : p = w := by
  apply Subtype.ext
  refine pair_eq k j l N f B h _ _ ?_ ?_
  · refine index_eq k l N x _ _ (known _ p.val.1.property) (known _ w.val.1.property)
      ht ?_ ?_
    · have he := read.marker p hp
      rw [hn] at he
      exact unique_term he (read.marker w hw)
    intro i
    rw [read.guard p hp i,read.guard w hw i,hn]
  intro z i
  rw [read.entry p hp z i,read.entry w hw z i,hn]

theorem grouped (known : ∀ u ∈ B, Known k l N x u)
    (read : Decodes k j l N f B h T J names pos) (S : Finset (Fin q))
    (g : Fin m → Fin q) (a : Fin q → Tape k) :
    (∑ i ∈ J with names i = g ∧ tapes k l N f B T i = a,
      tapeMass k l N f B S T i) ≤ ∏ i, μ k S i (a i) := by
  let U := J.filter fun i => names i = g ∧ tapes k l N f B T i = a
  change (∑ i ∈ U, tapeMass k l N f B S T i) ≤ _
  by_cases ex : U.Nonempty
  · obtain ⟨p,hp⟩ := ex
    have a1 := mem_filter.mp hp
    rw [sum_eq_single_of_mem p hp]
    · rw [← a1.2.2]
      exact le_rfl
    intro w hw ne
    have b1 := mem_filter.mp hw
    exact False.elim (ne (recover k j l N x f B h T J names pos known read w p
      b1.1 a1.1 (b1.2.1.trans a1.2.1.symm) (b1.2.2.trans a1.2.2.symm)))
  rw [not_nonempty_iff_eq_empty.mp ex,sum_empty]
  exact prod_nonneg fun _ _ => by unfold μ; positivity
end Recovery

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Recovery.recover
#print axioms MarkerTerms.Paid.Recovery.grouped
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
