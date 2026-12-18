import Uniform2754ChainRepairDepart
import Uniform2754ChainRepairRate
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


namespace Coins
open PhysicalRanks Paired
variable {D S : Finset Seed} {r : Run} {M : ℚ} {t d : ℕ}
namespace Depart
variable (u : Depart w D d M)
include u

theorem cost : 0≤again d M := div_nonneg (sparseNonneg _ u.sparse) (by positivity)

theorem atSite (sub : S⊆D) (l : t≤44)
    (late : ∀ x∈S,d+directLag d≤t)
    (eq : ∀ x∈S,∀ y∈S,(play x).site t=(play y).site t) :
    Sparse play blank S t (again d M) := by
  rcases S.eq_empty_or_nonempty with e|⟨x,m⟩
  · intro U q _
    have k : U=∅ := eq_empty_of_forall_notMem fun y j => notMem_empty _ (e ▸ q j)
    rw [k,card_empty,Nat.cast_zero,zero_mul];exact u.cost
  have v := late x m
  have h := Reentry.Partial.pin u.sparse sub (by omega : d≤t) l
    (fun y j => u.same y (sub j) x (sub m)) (fun y j => eq y j x m)
  apply sparseMono _ h (Subset.refl _)
  rw [again,←mul_one_div]
  exact mul_le_mul_of_nonneg_left (siteLate (by omega) l (by omega)) (sparseNonneg _ u.sparse)

theorem nextMark {i j n : ℕ} (h : d ≤ i) (l : i<36) (small : j≤8)
    (sub : S⊆D) (e : ∀ x∈S,inGroup (play x) w i 8 j n) :
    Club play w S i j (again d M) := by
  refine ⟨l,small,u.cost,fun x m => (e x m).hit,?_⟩
  intro V q eq
  refine u.atSite (q.trans sub) (by omega) ?_ eq
  intro x m
  obtain ⟨z,a,b,r⟩ := (e x (q m)).hit
  have p := size_pos j
  have k := (Reentry.Partial.limits (i:=i) (j:=j) (x:=z) (rev:= !w.dir i)
    h (u.away _ (sub (q m))) ⟨a,by omega,r⟩).2.1 le_rfl
  unfold directLag;omega

theorem run (v : r.valid8) (e : r.toll=1) :
    ((Reentry.Partial.pool play w D r).card:ℚ) ≤ bits8 r * again d M := by
  have z := u.age
  obtain ⟨_,l,b⟩ := Run.span8 v (show r≠.dark by rintro rfl;contradiction)
  let V := Reentry.Partial.pool play w D r
  have m (x : Seed) (h : x∈V) : Models8 (play x) w r := (mem_filter.mp h).2
  have y : Sparse play blank V (36+r.first8) (again d M) := by
    refine u.atSite (filter_subset _ _) (by omega) ?_ (fun x h y g =>
      (prescribedSite8 (m x h) e).trans (prescribedSite8 (m y g) e).symm)
    intro x h
    have a := Run.arriving8 v e
    rw [←(m x h).2 _ (by omega)] at a
    have demand : Reentry.Demand (play x) w (36+r.first8) := Or.inl ((arrivalEq _ _ _).mp a)
    rw [show 36+r.first8=d+(36+r.first8-d) by omega] at demand
    have := (ageNarrow (u.away x (mem_filter.mp h).1) le_rfl demand).1
    unfold directLag;omega
  rw [bits8,div_mul_eq_mul_div,one_mul]
  exact longPrice v (by rintro rfl;contradiction) y (Subset.refl _) m
#print axioms nextMark
#print axioms run
end Depart
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

