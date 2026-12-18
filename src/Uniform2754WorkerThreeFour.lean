import Uniform2754WorkerThreeLink
import Uniform2754OrdinaryHistoryPositive

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Four
open Contacts Batch Paths Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

def names (s : Fin 3) : Names 4 := (s, firstThree (by decide))

variable (k : Fin 3) (j : ℕ) (r : Ticket)

theorem free (s : Fin 3) (x : Ticket) :
    assigned k j r (names s) (Fin.last 3) x := by
  have h (i : Fin 3) : Fin.last 3 ≠ (names s).2 i := by
    intro he
    have e : 3 = i.val := congrArg Fin.val he
    omega
  exact ⟨fun e => (h 0 e).elim, fun e => (h 1 e).elim, fun e => (h 2 e).elim⟩

abbrev Reports := Fin 3 → Report k j r

def append (v : Reports k j r) (m : Report k j r) : Fin 4 → Report k j r :=
  Fin.snoc v m

def restMass (v : Reports k j r) :=
  avg fun x : Ticket =>
    Masks.ind (acceptsProbes j (pooling k j r (append k j r v (report k j r x))))

theorem eliminate (s : Fin 3) (v : Reports k j r) :
    (∑ m : Report k j r, localMass k j r (names s) (Fin.last 3) m *
      Masks.ind (acceptsProbes j (pooling k j r (append k j r v m)))) =
    restMass k j r v := by
  simp only [localMass, massAt, restMass, avg, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  apply congrArg (fun z : ℚ => z / (Fintype.card Ticket : ℚ))
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (report k j r x)]
  · rw [if_pos rfl, Masks.ind, if_pos (free k j r s x), one_mul]
  · intro m _ hn
    rw [if_neg (Ne.symm hn), zero_mul]
  · simp

def tripleMass (s : Fin 3) (v : Reports k j r) :=
  ∏ h : Fin 3, localMass k j r (names s) h.castSucc (v h)

theorem split (s : Fin 3) :
    billAt k j r (names s) = ∑ v : Reports k j r, tripleMass k j r s v * restMass k j r v := by
  unfold billAt
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin 4 => Report k j r)),
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← eliminate k j r s, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  change (∏ h : Fin 4, localMass k j r (names s) h (append k j r v m h)) * _ = _
  rw [Fin.prod_univ_castSucc]
  simp only [append, Fin.snoc_last, Fin.snoc_castSucc, tripleMass, mul_assoc]
  rfl

def ordered (k : Fin 3) (j : ℕ) :=
  24 * ∑ s : Fin 3, avg fun r : Ticket =>
    ∑ v : Reports k j r, tripleMass k j r s v * restMass k j r v

theorem ordered_eq :
    (4:ℕ).descFactorial 3 * (∑ s : Fin 3, pinCost j k (names s)) =
      Load.unitCap k * ordered k j := by
  rw [show ((4:ℕ).descFactorial 3 : ℚ) = 24 by decide]
  simp only [names, positiveExpansion, ← mul_sum, ordered]
  rw [mul_left_comm]
  apply congrArg (fun z : ℚ => Load.unitCap k * (24 * z))
  refine sum_congr rfl fun s _ => ?_
  exact congrArg avg (funext fun r => split k j r s)

open _root_.Uniform2754.ThreeFold

/-- Only one free helper remains, all guard, cover and first-failure
conditions are still present inside restMass. -/
theorem target {R : _root_.Uniform2754.ThreeFold.Rates} {pre terminal : ℕ → ℕ → ℚ}
    (h : ordered 0 27 ≤ 1025/1024 * _root_.Uniform2754.ThreeFold.direct 4 27 R pre terminal) :
    physicalDomination 27 0 3 (firstThree (by decide)) R pre terminal := by
  change (((4:ℕ).descFactorial 3 : ℚ) * ∑ s : Fin 3, pinCost 27 0 (names s)) ≤ _
  rw [ordered_eq]
  exact mul_le_mul_of_nonneg_left h (Load.capPos 0)

#print axioms split
#print axioms target
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Four
