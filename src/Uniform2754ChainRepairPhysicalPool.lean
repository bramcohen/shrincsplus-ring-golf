import Uniform2754ChainRepairPhysicalPartition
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


namespace Forest.Physical
open Direct

def startBill (k : Fin 3) (n : ℕ) (p : ℕ → Fin 9 → ℚ) :=
  ∑ j : Fin 44, if j.val<26 then commonPrice k n * (∑ m,p j.val m) + 1/2^20 else 0

theorem startLe {p : ℕ → Fin 9 → ℚ} (h : ∀ j,j<26 → ∀ m,piece k n j m ≤ p j m) :
    fullPrice k n ≤ startBill k n p := by
  refine sum_le_sum fun j _ => ?_
  by_cases e : j.val<26
  · simp only [if_pos e]
    refine add_le_add_left (mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => ?_)
      (by unfold commonPrice Load.common; positivity)) _
    have l := h _ e m
    have eq (u : ℕ) (hu : u≤11) (same : u=11) :
        Return.OrbitBill.completeClass j.val u hu m =
          Return.OrbitBill.completeClass j.val 11 le_rfl m := by subst u;rfl
    rw [piece,eq (span j.val) (span_le j.val) (min_eq_left (by omega : 11 ≤ 45-j.val))] at l
    exact l
  simp only [if_neg e,le_refl]

def endBill (k : Fin 3) (e : ℕ) (p : ℕ → Fin 9 → ℚ) (gap : ℕ → ℚ) :=
  endpointWeight k e * lastPart (fun j => (∑ m,p j m) + if j<34 then gap j else 0)

theorem endLe {e : ℕ} {p : ℕ → Fin 9 → ℚ} {gap : ℕ → ℚ}
    (cover : ∀ j,26≤j → j<44 → ∀ m,piece k (e+1) j m ≤ p j m)
    (short : ∀ j,26≤j → j<34 → occurrenceCost (partialAt j 11) k (e+1) ≤ gap j) :
    grouped k e ≤ endBill k e p gap := by
  refine (groupLift k e).trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · refine sum_le_sum fun j _ => ?_
    by_cases lo : j.val<26
    · simp only [if_pos lo,le_refl]
    rw [if_neg lo,if_neg lo,partition]
    refine add_le_add (sum_le_sum fun m _ => cover _ (by omega) j.isLt m) ?_
    split
    · exact short j.val (by omega) (by omega)
    exact le_rfl
  unfold endpointWeight
  apply sum_nonneg
  intro i _
  split
  · unfold Load.common;positivity
  exact le_rfl

theorem missing {e : ℕ} (a : ¬AtEndpoint k e) : grouped k e=0 := by
  apply sum_eq_zero
  intro j hj
  by_cases m : dest k (j+1)=e
  · have h : ¬Active k (j+1) := fun r => a ⟨j,mem_range.mp hj,r,m⟩
    simp only [if_pos m,HighSource.weighted,if_neg h]
  exact if_neg m

def program (G : Fin 3 → ℕ → ℕ) (p : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (last : Fin 3 → ℕ → ℕ → ℚ) :=
  ∑ k : Fin 3, ∑ i∈range 98,
    ((if Active k (i+1) then startBill k (i+1) (p k (i+1)) + (G k (i+1):ℚ)/2^20 else 0) +
     (if AtEndpoint k i then endBill k i (p k (i+1)) (last k (i+1)) else 0))

theorem pool (G : Fin 3 → ℕ → ℕ) (p : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (last : Fin 3 → ℕ → ℕ → ℚ)
    (gap : ∀ k n,29 ≤ n → n ≤ 73 → Active k n → sharedInvoice k n (G k n))
    (start : ∀ k n,29 ≤ n → n ≤ 73 → Active k n →
      ∀ j,j<26 → ∀ m,piece k n j m ≤ p k n j m)
    (late : ∀ k e,AtEndpoint k e →
      ∀ j,26≤j → j<44 → ∀ m,piece k (e+1) j m ≤ p k (e+1) j m)
    (short : ∀ k e,AtEndpoint k e →
      ∀ j,26≤j → j<34 → occurrenceCost (partialAt j 11) k (e+1) ≤ last k (e+1) j) :
    largeBill (during deepRate) ≤ program G p last / 10^6 := by
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<10^6),mul_comm,billIdentity]
  refine sum_le_sum fun k _ => sum_le_sum fun i hi => add_le_add ?_ ?_
  · by_cases a : Active k (i+1)
    · rw [if_pos a]
      have m := activeRange k ⟨i,mem_range.mp hi⟩ a
      refine (activeLine k i (mem_range.mp hi) a).trans (((gap k _ a.1 m a).paid a.1 m).trans ?_)
      exact add_le_add_left (startLe (start k _ a.1 m a)) _
    rw [if_neg a,HighSource.weighted,if_neg a]
  by_cases a : AtEndpoint k i
  · rw [if_pos a]
    exact endLe (late k i a) (short k i a)
  rw [if_neg a,missing a]

#print axioms pool
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

