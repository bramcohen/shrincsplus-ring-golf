import HeavyTriangleStep2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Packed.Triangle

open Reentry.Partial

def scan (B : ℕ) (xs : List Mix) := xs.foldr (advance B) (start B)

theorem scan_eq {B : ℕ} (xs : List Mix) (ok : ∀ m ∈ xs, m.small)
    (fit : 2^57 * 4096^xs.length < B) :
    Bounded B (scan B xs) (2^57 * 4096^xs.length) ∧
      ∀ c r : ℕ, (atCell B (scan B xs) c r : ℚ) =
        ((1020^5 : ℕ) : ℚ) * 2048^xs.length * applyLanes id Close.countPay (xs.map Mix.lane) c r := by
  induction xs with
  | nil =>
    simp only [List.length_nil,pow_zero,mul_one] at fit ⊢
    exact ⟨start_bound fit,fun c r => by
      rw [scan,List.foldr_nil,start_eq fit,num44_eq] <;> rfl⟩
  | cons m xs ih =>
    rw [List.length_cons,pow_succ (4096 : ℕ) xs.length,← mul_assoc] at fit
    obtain ⟨old,rep⟩ := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha)) (by omega)
    have pos : 0 < B := by omega
    have hm := ok m (by simp)
    rw [List.length_cons,pow_succ 4096,← mul_assoc]
    change Bounded B (advance B m (scan B xs)) _ ∧ _
    refine ⟨(advance_spec pos hm old fit).1,?_⟩
    intro c r
    change (atCell B (advance B m (scan B xs)) c r : ℚ) = _
    rw [update pos hm old fit,Mix.combine,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_mul,rep,rep,rep,List.map_cons,applyLanes,pow_succ (2048 : ℚ) xs.length]
    simp only [Mix.lane,id_eq]
    ring

#print axioms scan_eq
end Packed.Triangle
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
