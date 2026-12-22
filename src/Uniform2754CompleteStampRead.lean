import Uniform2754CompleteBinBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

abbrev FeeReader := (Sizes → ℚ) → Sizes → ℚ

def stopFee (_ : Sizes) : ℚ := 1

/-- A record consumes exactly its own size pairs before the next slot starts. -/
structure ReadsPairs (L : FeeReader) (xs : Sizes) : Prop where
  even : xs.length % 2 = 0
  nn : 0 ≤ L stopFee xs
  join : ∀ E ys, L E (xs ++ ys) = L stopFee xs * E ys

theorem reads_nil : ReadsPairs (fun E => E) [] := by
  constructor
  · rfl
  · exact zero_le_one
  · simp [stopFee]

theorem ReadsPairs.append {L K : FeeReader} {xs ys : Sizes}
    (a : ReadsPairs L xs) (b : ReadsPairs K ys) :
    ReadsPairs (fun E => L (K E)) (xs ++ ys) := by
  constructor
  · rw [List.length_append,Nat.add_mod,a.even,b.even]
  · rw [a.join]
    exact mul_nonneg a.nn b.nn
  · intro E zs
    rw [List.append_assoc,a.join,b.join,a.join,mul_assoc]

theorem visit_nn (v : Visit) (b : Bool) : 0 ≤ v.fee 1 b := by
  unfold Visit.fee Wide.Repair.tariff
  simp only [Wide.Repair.returned,Reentry.Partial.Flex.reused]
  split_ifs <;> positivity

theorem reads_pair (v : Visit) {m : ℕ} {xs : Sizes} (h : xs ∈ pairSizes v m)
    (L : ℕ → FeeReader) {ys : Sizes} (a : ReadsPairs (L m) ys) :
    ReadsPairs (fun E => visitFee v (fun k => L k E)) (xs ++ ys) := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp h
  have e : m - r + r = m := Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hr))
  constructor
  · have hy := a.even
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  · simp only [List.cons_append,List.nil_append,visitFee,e]
    exact mul_nonneg (mul_nonneg (pow_nonneg (visit_nn v true) _)
      (pow_nonneg (visit_nn v false) _)) a.nn
  · intro E zs
    simp only [List.cons_append,List.nil_append,visitFee,e,a.join,mul_assoc]

#print axioms reads_pair

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
