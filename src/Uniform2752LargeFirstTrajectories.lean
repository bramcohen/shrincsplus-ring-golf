import Uniform2752LargeFirstAtoms

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Cases

def compulsory : Change → Block → Option Step
  | .forced d, z => if z = block d then some (step d) else none
  | _, _ => none

def erased : Change → Block → Option Step
  | .free d, z => if z = block d then some (step d) else none
  | _, _ => none

theorem product (F : Block → Option Step → Option Step → ℚ)
    (g : ℚ) (c : Change) :
    (∏ z, F z (compulsory c z) (erased c z)) * g =
      payoff (fun z => F z none none) (fun z a => F z none (some a))
        (fun z a => F z (some a) none) g c := by
  cases c with
  | normal => rfl
  | free d =>
    rw [← mul_prod_erase _ _ (mem_univ (block d))]
    simp only [compulsory,erased,payoff,if_pos rfl]
    refine congrArg (· * g) (congrArg (F (block d) none (some (step d)) * ·)
      (prod_congr rfl fun z hz => ?_))
    rw [if_neg (mem_erase.mp hz).1]
  | forced d =>
    rw [← mul_prod_erase _ _ (mem_univ (block d))]
    simp only [compulsory,erased,payoff,if_pos rfl]
    refine congrArg (· * g) (congrArg (F (block d) (some (step d)) none * ·)
      (prod_congr rfl fun z hz => ?_))
    rw [if_neg (mem_erase.mp hz).1]

end Cases

namespace Tariff
open Cases

abbrev Sample (p : Tariff) (k : Fin 3) (t : Timeline) (c : Change) (z : Fin 11) :=
  Rank.Atoms (Paths.radix z.val) ((p.rates k).law z) (compulsory c z)
    (t.state z.castSucc) (t.arrivals z)

def blockCost (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline)
    (b : Directions) (c : Change) (z : Fin 11) (x : p.Sample k t c z) :=
  let s := (p.rates k).slots p.initial j z
  let i := t.state z.castSucc
  let h := t.state z.succ
  Rank.atom (Rank.digitsAt z) (b z) s.law (compulsory c z) i h (t.arrivals z)
    (s.toll j z i h (erased c z)) x

abbrev History (p : Tariff) (k : Fin 3) (t : Timeline) (c : Change) :=
  (z : Fin 11) → p.Sample k t c z

def cost (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline)
    (b : Directions) (c : Change) (x : p.History k t c) :=
  let h := t.state (Fin.last 11)
  (∏ z, p.blockCost k j t b c z (x z)) * (p.rates k).guard (decide (4 ≤ h.2.val)) h.1

theorem cost_sum (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline)
    (b : Directions) (c : Change) :
    (∑ x, p.cost k j t b c x) = p.caseValue k j t b c := by
  let h := t.state (Fin.last 11)
  have eq (z : Fin 11) : (∑ x, p.blockCost k j t b c z x) =
      p.entry k j t b z (compulsory c z) (erased c z) := by
    unfold blockCost entry
    dsimp only
    exact Rank.sum_atom ..
  unfold cost
  dsimp only
  rw [← sum_mul,← Fintype.prod_sum (p.blockCost k j t b c)]
  simp only [eq]
  exact product (p.entry k j t b) ((p.rates k).guard (decide (4 ≤ h.2.val)) h.1) c

end Tariff

namespace Tariff
open Cases

theorem blockCost0 (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline)
    (b : Directions) (c : Change) (z : Fin 11) (x : p.Sample k t c z) :
    0 ≤ p.blockCost k j t b c z x := by
  let s := (p.rates k).slots p.initial j z
  exact Rank.atom_nonneg (Rank.digitsAt z) (b z) s.law (compulsory c z)
    (t.state z.castSucc) (t.state z.succ) (t.arrivals z) _
    (s.toll0 j z _ _ (erased c z)) x

theorem cost0 (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline)
    (b : Directions) (c : Change) (x : p.History k t c) : 0 ≤ p.cost k j t b c x :=
  mul_nonneg (prod_nonneg fun z _ => p.blockCost0 k j t b c z (x z)) (p.guard0 k _ _)

theorem aggregate (p : Tariff) (k : Fin 3) (q e j : ℕ) (t : Timeline)
    (ht : admissible k q e t) (hj : j < 36) (b : Directions)
    (dirs : (i : Fin 6) → (Fin (i.val+1+1) → Bool) → Directions) :
    p.initial.zero * (∑ x, p.cost k j t b .normal x) +
      (∑ i : Fin 6, p.initial.mass i *
        ((∑ w, ∑ x, p.cost k j t (dirs i w) (readWord (i.val+1) j w) x) /
          (Fintype.card (Fin (i.val+1+1) → Bool) : ℚ))) =
        scheduleBill (p.rates k) Rank.alphabet p.initial k q e j t := by
  simp only [cost_sum]
  exact p.oriented k q e j t ht hj b dirs

end Tariff

#print axioms Cases.product
#print axioms Tariff.cost_sum
#print axioms Tariff.cost0
#print axioms Tariff.aggregate
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
