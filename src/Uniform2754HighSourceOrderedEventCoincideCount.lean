import Uniform2754HighSourceOrderedEventSetRec
/-!
Counting lemma for coinciding vertices of two root trees (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

Two vertices at one date, `u < A` below one root and `u' < B` below another, sit at the sites `2^i ra + u` and `2^i' ra' + u'` (mod 2049).  They coincide iff `(u + K) % 2049 = (u' + K') % 2049` with `K = 2^i ra`, `K' = 2^i' ra'`.  `coincide_count` : the number of such pairs `(u, u')` in `[0, A) x [0, B)` is at most `B * ((A + 2048) / 2049)`, for every `K K'` (so for every target path): the first-moment count `A B / 2049` plus a rounding term, no uniformity lemma.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
noncomputable section

theorem coincide_count (A B K K' : ℕ) :
    ((Finset.range A ×ˢ Finset.range B).filter
      (fun p : ℕ × ℕ => (p.1 + K) % 2049 = (p.2 + K') % 2049)).card ≤ B * ((A + 2048) / 2049) := by
  have h1 : ((Finset.range A ×ˢ Finset.range B).filter
      (fun p : ℕ × ℕ => (p.1 + K) % 2049 = (p.2 + K') % 2049)).card ≤
      (Finset.range B ×ˢ Finset.range ((A + 2048) / 2049)).card := by
    refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.2, p.1 / 2049)) ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have h2 := Finset.mem_product.mp hp'.1
      have h3 := Finset.mem_range.mp h2.1
      have h4 := Finset.mem_range.mp h2.2
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr h4, Finset.mem_range.mpr ?_⟩)
      show p.1 / 2049 < (A + 2048) / 2049
      omega
    · intro p hp q hq hpq
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      have e1 : p.2 = q.2 := congrArg Prod.fst hpq
      have e2 : p.1 / 2049 = q.1 / 2049 := congrArg Prod.snd hpq
      have h5 := hp'.2
      have h6 := hq'.2
      rw [e1] at h5
      have h7 : p.1 = q.1 := by omega
      exact Prod.ext h7 e1
  simpa [Finset.card_product] using h1

#print axioms coincide_count
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
