import HeavyColumnFibre2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower.Exchange


open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks Reentry
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

variable {L : Type} [Fintype L] [DecidableEq L] {c n : ℕ}
  (k : Fin 3) (w : Trials L → ℚ) (d : Fin n → ↥shifts) (e : ListKey L c n)

theorem mean_observed (G : ChargeAt k (All L)) (h : blind k (names e) G) :
    avg (observed k G) = tapeAvg k G := by
  letI : Nonempty Column := Fintype.card_pos_iff.mp (by rw [cardColumn]; decide)
  have a := raw_mean k (names e) G (fun _ => 1) h
  rw [avgConst,mul_one] at a
  rw [show observed k G = raw k (names e) G (fun _ => 1) by
    funext v
    change observed k G v = observed k G v * 1
    rw [mul_one]]
  exact a

def emptyOffset : Fin 0 → ↥shifts := Fin.elim0

theorem empty_sites (v : Trials L) (f : ListKey L c 0) (home : leftNames f = centers k v) :
    aligned k (names f) (target k v).x emptyOffset v := by
  rintro (_|i)
  · rfl
  cases i with
  | inl i =>
    have h : f (.inl i) ∈ centers k v := by
      rw [← home]
      exact mem_image_of_mem (fun j => f (.inl j)) (mem_univ i)
    exact (mem_filter.mp h).2
  | inr i => exact Fin.elim0 i

theorem empty_pay (v : Trials L) (size : 0 < w v → (centers k v).card = c) :
    w v ≤ ∑ f ∈ canonical (L:=L) c 0, observed k (envelope k w emptyOffset f) v := by
  have nn (f : ListKey L c 0) (_ : f ∈ canonical c 0) :
      0 ≤ observed k (envelope k w emptyOffset f) v :=
    envelope_nn k w emptyOffset f _ _ _ _
  by_cases pos : 0 < w v
  · obtain ⟨f,hf,home,_⟩ := canonical_ok (n:=0) _ (size pos)
      (fun i => Fin.elim0 i) (fun i _ _ => Fin.elim0 i) (fun i => Fin.elim0 i)
    exact (maximum k w emptyOffset f v home (empty_sites k v f home)).trans
      (single_le_sum nn hf)
  exact (not_lt.mp pos).trans (sum_nonneg nn)

#print axioms mean_observed
#print axioms empty_sites
#print axioms empty_pay
end GuardPower.Exchange
end
end Uniform2752.Heavy.Middle
