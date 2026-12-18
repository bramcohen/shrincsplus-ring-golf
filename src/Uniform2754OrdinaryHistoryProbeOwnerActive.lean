import Uniform2754OrdinaryHistoryProbeOwnerCell
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Signed
variable {D : Type} [DecidableEq D] {d : D} {S V : Finset D}

theorem expandMix (g : D → ℚ × ℚ) (V : Finset D) (L : List D) (h : L.Nodup)
    (f : ℕ → ℚ) (n : ℕ) :
    mix (L.map (booked g V)) f n = contrib g L.toFinset V f n := by
  induction L generalizing n with
  | nil => simp [mix,contrib,term]
  | cons d L ih =>
    obtain ⟨hd,hl⟩ := List.nodup_cons.mp h
    have h0 : d ∉ L.toFinset := by simpa using hd
    rw [List.map_cons,mix,ih hl,ih hl,List.toFinset_cons,contrib,contrib,contrib,
      splitOne h0,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro U hu
    have hm : d ∉ U := fun a => h0 (mem_powerset.mp hu a)
    rw [addTerm g V U h0,countStep U V hm,
      show term g (insert d L.toFinset) V U =
        (if d ∈ V then 0 else (g d).1)*term g L.toFinset V U from by
          rw [term,prod_insert h0,if_neg hm,term]]
    by_cases k : d ∈ V
    · simp only [booked,if_pos k,add_zero];ring
    simp only [booked,if_neg k,show n+1+(U \ V).card=n+((U \ V).card+1) by omega]
    ring

theorem termMask (g : D → ℚ × ℚ) (V U : Finset D) (h : V ⊆ S) :
    term g S V U = if V ⊆ U then term g S ∅ U else 0 := by
  split
  · rename_i k
    apply prod_congr rfl
    intro i _
    by_cases e : i ∈ V
    · rw [if_pos (k e),if_pos (k e)]
    simp [e]
  rename_i k
  obtain ⟨i,hi,hm⟩ := not_subset.mp k
  exact prod_eq_zero (h hi) (by simp [hm,hi])

#print axioms expandMix
#print axioms termMask
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
