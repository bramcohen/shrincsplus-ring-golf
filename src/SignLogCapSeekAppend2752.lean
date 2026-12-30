import SignLogCapSeekSuspend2752

/-! A bank append (docs/reduction/SignLogSeekInvariant2752.md, "Physical banks"): the
next record of frame i is slot n i, so the entries and every tag chain grow by a snoc,
and only the chain of the new record's tag gains it. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree)
set_option autoImplicit false

variable {l : Tree} {s u : M} {n n' : Counts} {i : ℕ}

theorem entries_succ (count : n' i = n i + 1) :
    entries l n' i = entries l n i ++ [slot l i (n i)] := by
  unfold entries
  rw [count,List.range_succ,List.map_append]
  rfl

/-- Old tags kept, the chain at tag z gains the new slot exactly when its tag is z. -/
theorem chainAt_succ (count : n' i = n i + 1)
    (tags : ∀ a < n i, rd u (slot l i a + 24) = rd s (slot l i a + 24)) (z : Word) :
    chainAt l u n' i z = chainAt l s n i z ++
      (if rd u (slot l i (n i) + 24) = z then [slot l i (n i)] else []) := by
  unfold chainAt
  rw [entries_succ count,List.filter_append]
  congr 1
  · unfold entries
    apply List.filter_congr
    intro q hq
    simp only [List.mem_map,List.mem_range] at hq
    obtain ⟨a,ha,rfl⟩ := hq
    rw [tags a ha]
  · simp only [List.filter_cons,List.filter_nil]
    by_cases e : rd u (slot l i (n i) + 24) = z
    · rw [if_pos (beq_iff_eq.mpr e),if_pos e]
    · rw [if_neg (by rw [beq_eq_false_iff_ne.mpr e]; decide),if_neg e]

/-- A chain at a tag other than the new record's is unchanged. -/
theorem chainAt_other (count : n' i = n i + 1)
    (tags : ∀ a < n i, rd u (slot l i a + 24) = rd s (slot l i a + 24)) {z : Word}
    (ne : rd u (slot l i (n i) + 24) ≠ z) :
    chainAt l u n' i z = chainAt l s n i z := by
  rw [chainAt_succ count tags,if_neg ne,List.append_nil]

#print axioms entries_succ
#print axioms chainAt_succ
#print axioms chainAt_other
end Alias29.U2752.LogHeads.Bucket.Site.S11
