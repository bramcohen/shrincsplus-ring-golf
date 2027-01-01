import Uniform2752LargeFirstReadAccountCases
import Uniform2752InteriorBandTriples

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Contacts.Sieve.Large

theorem triple_age {D : Finset (List Arc)} (en : ∀ xs ∈ D, Enumerated xs)
    (three : ∀ xs ∈ D, xs ∈ triples) (d : Fin 6)
    (hit : (D.filter fun xs => nearTag xs = d.val+1).Nonempty) : d.val ≤ 1 := by
  obtain ⟨xs,h⟩ := hit
  obtain ⟨mem,tag⟩ := mem_filter.mp h
  obtain ⟨i,age,_⟩ := tag_index (en xs mem) d tag
  have short : ∀ ys ∈ triples, ∀ x ∈ ys, x.1.val ≤ 1 := by decide +kernel
  exact age ▸ short xs (three xs mem) _ (List.get_mem xs i)

#print axioms triple_age
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
