import Uniform2754HighSourceOrbitPermit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 19000
set_option linter.constructorNameAsVariable false

variable {n m : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket)
abbrev Seat (k : Fin 3) (y : Ticket) (n m : ℕ) :=
  Finset (Fin n) → Fin m.factorial → {v : Slot // siteEligible k y v}

def occupied (p : Ticket → Path) (c : ℕ) (v : Permit k y n m)
    (a : Seat k y n m) (b : Bucket n) (z : Ticket) :=
  Masks.ind ((survivors (survivor k y) b).card=c) *
    ∑ T ∈ ((survivors (survivor k y) b)ᶜ).powersetCard m,
      ∑ l : Fin m.factorial,Masks.ind (¬Twin.centered p (Event.path k y) z ∧
        (p z).site (a T l).val.t=(a T l).val.u) *
          ∏ j ∈ T,Masks.ind ((v.plan T l j).hit k (b j))

theorem indPos (P : Prop) : 0≤Masks.ind P := by unfold Masks.ind;split <;> norm_num
private theorem collectAvg {X A : Type} [Fintype X] (S : Finset A) (f : X → A → ℚ) :
    avg (fun z => ∑ a ∈ S,f z a)=∑ a ∈ S,avg (fun z => f z a) := by
  unfold avg
  rw [sum_comm,sum_div]

theorem occupiedBound (p : Ticket → Path) (h : Seeded p (Event.path k y) (i+1))
    (c : ℕ) (v : Permit k y n m) (a : Seat k y n m) (b : Bucket n) :
    avg (fun z => occupied k y p c v a b z) ≤
      ((1-chance (i+1))*(2/2048))*routeCost k y c m v.plan b := by
  unfold occupied routeCost
  rw [avgMultiple,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (indPos _)
  rw [collectAvg,mul_sum]
  apply sum_le_sum
  intro T _
  rw [collectAvg,mul_sum]
  apply sum_le_sum
  intro l _
  obtain ⟨lo,hi,tg⟩ := (a T l).property
  have q := carrierMass h (a T l).val lo hi tg
  have e {X : Type} [Fintype X] (f : X → ℚ) (r : ℚ) :
      avg (fun z => f z*r)=avg f*r := by
    unfold avg
    rw [←sum_mul,div_mul_eq_mul_div]
  rw [e]
  exact mul_le_mul_of_nonneg_right q (prod_nonneg fun _ _ => indPos _)
#print axioms occupiedBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
