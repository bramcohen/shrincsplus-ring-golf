import Uniform2752RetainedColumns
import Uniform2752RetainedPaths

/-! RetainedContact2752 §§8–9. Sum the position comparisons over
initial owner sets, then inject the admissible timelines into the
difference of the two contractions. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Physical.Data
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {q : ℕ} {p : Data q} [Fintype p.Shift] {k : Fin 3} {e j : ℕ} {b : Bool}

structure Positions (p : Data q) [Fintype p.Shift] (k : Fin 3) (j : ℕ) (b : Bool)
    (t : p.Timeline) where
  h : ℕ
  count : ∀ n : Fin 5, (Fin n.val → p.Shift) → ℕ
  x : Finset (Fin q) → ℚ
  nn : ∀ S : Finset (Fin q), S.card = p.incoming t → 0 ≤ x S
  bare : ∀ S : Finset (Fin q), S.card = p.incoming t → x S ≤ p.groupedBill k j b t S 0 Fin.elim0
  columns : ∀ S : Finset (Fin q), S.card = p.incoming t → x S ≤
    ∑ n : Fin 5, ∑ δ, (count n δ : ℚ) / denom h n.val * p.groupedBill k j b t S n δ

namespace Positions
variable {t : p.Timeline} (u : Positions p k j b t)

def value := ∑ S ∈ powersetCard (p.incoming t) (univ : Finset (Fin q)), u.x S

def charge := (q.choose (p.incoming t) : ℚ) *
  (mixture p.initial j (p.price k j t 0) * p.guard t u.h u.count)

theorem owners (hj : j < 36) (cap : p.physicalCap k e j b) (ht : p.admissible k e t) :
    u.value ≤ u.charge := by
  unfold value charge
  have le (S : Finset (Fin q)) (hs : S ∈ powersetCard (p.incoming t) univ) :=
    p.guarded hj cap t ht S (mem_powersetCard.mp hs).2 u.h u.count
      (u.nn S (mem_powersetCard.mp hs).2) (u.bare S (mem_powersetCard.mp hs).2)
      (u.columns S (mem_powersetCard.mp hs).2)
  refine (sum_le_sum le).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]

end Positions

variable {I S A : Type} [Fintype I] [Fintype S] [Fintype A]

theorem contraction (hj : j < 36) (cap : p.physicalCap k e j b)
    (t : I → p.Timeline) (valid : ∀ i, p.admissible k e (t i))
    (u : ∀ i, Positions p k j b (t i))
    (v w : PairVec S) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ts : List (Paths.Step S A)) (route : I ↪ Paths.Full ts)
    (peak : ∀ i, Paths.selected ts (route i))
    (price : ∀ i, (u i).charge ≤ Paths.cost v w ts (route i)) :
    ∑ i, (u i).value ≤ Paths.total true v w ts - Paths.total false v w ts := by
  refine (sum_le_sum fun i _ => (u i).owners hj cap (valid i)).trans ?_
  refine Paths.preimages v w hv hw ts route _ peak ?_
  intro path hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have eq : (univ.filter fun a => route a = route i) = {i} := by
    ext a
    rw [mem_filter,mem_singleton,and_iff_right (mem_univ a)]
    exact route.injective.eq_iff
  rw [eq,sum_singleton]
  exact price i

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Physical.Data
