import Uniform2754ChainRepairOwnerPool
import Uniform2754ChainRepairOuterPool
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace RawGroups
variable {I : Type}

def sumTerms (S : Finset (Demand n)) (w : Demand n → ℚ) (b : ℕ) :=
  ∑ xs∈S,w xs * SheetMass.freshCount (unused xs).card b

theorem single (S : Finset (Demand n)) (u : Pattern) (e : ∀ xs∈S,code xs=u)
    (w : Demand n → ℚ) (v : Fin n → ℚ) {m : ℚ} (nn : 0 ≤ m)
    (lo : ∀ i,1/2048  ≤  v i)
    (pay : ∀ xs∈S,w xs  ≤  m * (∏ i∈owners xs,v i) * returnPrice xs) (b : ℕ) :
    sumTerms S w b  ≤  m*(1/2:ℚ)^u.bits * orderedCost univ v (u.degree+b) := by
  have g := collective S u e v (fun i => le_trans (by norm_num) (lo i))
  have a := extend v lo u.degree b
  have nn' : 0 ≤ SheetMass.freshCount (n-u.degree) b := by unfold SheetMass.freshCount;positivity
  have y := (mul_le_mul_of_nonneg_right g nn').trans a
  refine le_trans ?_ (mul_le_mul_of_nonneg_left y (by positivity))
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun xs h => ?_
  rw [unspent,e xs h]
  refine (mul_le_mul_of_nonneg_right (pay xs h) nn').trans (le_of_eq ?_)
  rw [bitsPrice,show extraBits xs=u.bits from congrArg Pattern.bits (e xs h)]
  ring

theorem aggregate (S : Finset (Demand n)) (u : Pattern) (e : ∀ xs∈S,code xs=u)
    (w : Demand n → ℚ) (H : Finset I) (v : I → Fin n → ℚ) (m : I → ℚ)
    (nn : ∀ i∈H,0 ≤ m i) (lo : ∀ i∈H,∀ a,1/2048  ≤  v i a)
    (pay : ∀ xs∈S,w xs  ≤  ∑ i∈H,m i * (∏ a∈owners xs,v i a) * returnPrice xs)
    (b : ℕ) :
    sumTerms S w b  ≤  (1/2:ℚ)^u.bits * ∑ i∈H,m i * orderedCost univ (v i) (u.degree+b) := by
  calc
    _  ≤  ∑ i∈H,sumTerms S (fun xs => m i * (∏ a∈owners xs,v i a) * returnPrice xs) b := by
      unfold sumTerms
      rw [sum_comm (s:=H)]
      refine sum_le_sum fun xs h => ?_
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (pay _ h) (by unfold SheetMass.freshCount;positivity)
    _  ≤  _ := by
      rw [mul_sum]
      refine sum_le_sum fun i h => ?_
      rw [←mul_assoc,mul_comm ((1/2:ℚ)^u.bits)]
      exact single _ u e _ (v i) (nn i h) (lo i h) (fun _ _ => le_rfl) b

def rollup (H : Finset I) (v : I → Fin n → ℚ) (m : I → ℚ) (j : ℕ) :=
  ∑ i∈H,m i*orderedCost univ (v i) j

theorem byPattern (S : Finset (Demand n)) (w : Demand n → ℚ)
    (H : Finset I) (v : I → Fin n → ℚ) (m : I → ℚ)
    (nn : ∀ i∈H,0 ≤ m i) (lo : ∀ i∈H,∀ a,1/2048  ≤  v i a)
    (pay : ∀ xs∈S,w xs  ≤  ∑ i∈H,m i * (∏ a∈owners xs,v i a) * returnPrice xs)
    (b : ℕ) :
    sumTerms S w b  ≤  ∑ u∈S.image code,(1/2:ℚ)^u.bits * rollup H v m (u.degree+b) := by
  unfold sumTerms
  rw [←sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem code hx :
    ∀ x∈S,code x∈S.image code)]
  exact sum_le_sum fun u _ => aggregate _ u (fun _ h => (mem_filter.mp h).2)
    w H v m nn lo (fun x h => pay _ (mem_filter.mp h).1) b
#print axioms byPattern
end RawGroups
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

