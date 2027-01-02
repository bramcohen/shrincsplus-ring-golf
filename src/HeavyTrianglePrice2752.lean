import HeavyTriangleStep2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Packed.Triangle

open Reentry.Partial

set_option maxHeartbeats 1300000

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

def quote (j n a c i : ℕ) :=
  let xs := runs (center44 j) recent44 old44 n a c
  (atCell (base44 n) (scan (base44 n) xs) i 0 : ℚ) /
    (((1020^5 : ℕ) : ℚ)*2048^n)

theorem quote_eq {j n a c : ℕ} (lo : 40 ≤ j) (hi : j < 44)
    (ca : c ≤ a) (an : a ≤ n) (i : ℕ) (ii : i ≤ 1) :
    quote j n a c i = read44 j n a c i := by
  rw [← read44_eq lo hi ca an i ii]
  let xs := runs (center44 j) recent44 old44 n a c
  obtain ⟨hc,ec⟩ := center44_spec j lo hi
  have hr : recent44.lane = ⟨1+4/2048,4/2048,16/2048⟩ := by
    unfold recent44 Mix.lane
    congr 1 <;> norm_num
  have ho : old44.lane = ⟨1+1/2048,1/2048,1/2048⟩ := by
    unfold old44 Mix.lane
    congr 1 <;> norm_num
  have ok : ∀ m ∈ xs, m.small := by
    intro m hm
    simp only [xs,runs,List.mem_append,List.mem_replicate] at hm
    rcases hm with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)
    · exact hc
    · unfold Mix.small recent44; decide
    · unfold Mix.small old44; decide
  have len : xs.length = n := by
    simp only [xs,runs,List.length_append,List.length_replicate]
    omega
  have fit : 2^57 * 4096^xs.length < base44 n := by rw [len]; exact Nat.lt_succ_self _
  have e := (scan_eq xs ok fit).2 i 0
  have eq : xs.map Mix.lane = group44 j n a c := by
    simp [xs,runs,group44,grouped,ec,hr,ho]
  rw [len,eq] at e
  unfold quote
  exact (div_eq_iff (by positivity : ((1020^5 : ℕ) : ℚ)*2048^n ≠ 0)).mpr
    (e.trans (mul_comm _ _))

end Packed.Triangle
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
