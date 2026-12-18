import Uniform2754ChainRepairRoll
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

theorem thirdRate {m n : ℕ} (h : m+12≤n) (u : n≤44) :
    siteRate (n-m) ≤ (1/(2:ℚ)^(directLag m))/3 := by
  have e : ∀ i : Fin 45,12 ≤ i.val → siteRate i.val ≤ (1/(2:ℚ)^9)/3 := by decide +kernel
  rw [directLag,min_eq_left (by omega : 9 ≤ 44-m)]
  exact e ⟨n-m,by omega⟩ (by dsimp;omega)

namespace Depart
variable (u : Depart w D d M)
include u
theorem far (sub : S⊆D) (l : t≤44) (age : d+12≤t)
    (eq : ∀ x∈S,∀ y∈S,(play x).site t=(play y).site t) :
    Sparse play blank S t (again d M / 3) := by
  rcases S.eq_empty_or_nonempty with e|⟨x,m⟩
  · intro U q _
    have k : U=∅ := eq_empty_of_forall_notMem fun y j => notMem_empty _ (e ▸ q j)
    rw [k,card_empty,Nat.cast_zero,zero_mul];exact div_nonneg u.cost (by decide)
  have h := Reentry.Partial.pin u.sparse sub (by omega : d≤t) l
    (fun y j => u.same y (sub j) x (sub m)) (fun y j => eq y j x m)
  apply sparseMono _ h (Subset.refl _)
  rw [again,←mul_one_div M, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (thirdRate age l) (sparseNonneg _ u.sparse)

theorem lateMark {i j n : ℕ} (age : d+12≤ i+1+j) (l : i<36) (small : j≤8)
    (sub : S⊆D) (e : ∀ x∈S,inGroup (play x) w i 8 j n) :
    Club play w S i j (again d M/3) := by
  refine ⟨l,small,div_nonneg u.cost (by decide),fun x m => (e x m).hit,?_⟩
  exact fun V q eq => u.far (q.trans sub) (by omega) age eq

theorem visitRun (lo : d≤ s) (stop : s+4≤36) (v : r.valid) (toll : r.toll=1)
    (m : ∀ x∈D,Models (play x) w s r) (b : Bool)
    (late : b=true → d+12 ≤ s+r.first) :
    Credit.holds w (s+4) D
      (Credit.done s r (if b then again d M / 3 else again d M)) := by
  have nz : r≠.dark := by rintro rfl;contradiction
  obtain ⟨_,_,_⟩ := Run.span v nz
  apply Credit.afterRun v nz stop m
  apply paidAt m nz v (by omega)
  have eq (x) (hx : x∈D) (y) (hy : y∈D) :=
    (Reentry.contact (m x hx) toll).2.trans (Reentry.contact (m y hy) toll).2.symm
  cases b
  · refine u.atSite (Subset.refl _) (by omega) ?_ eq
    intro x hx
    have a : Reentry.Demand (play x) w (s+r.first) := Or.inl ((Reentry.contact (m x hx) toll).1)
    rw [show s+r.first=d+(s+r.first-d) by omega] at a
    have := (ageNarrow (u.away x hx) le_rfl a).1
    unfold directLag;omega
  exact u.far (Subset.refl _) (by omega) (late rfl) eq

#print axioms visitRun
#print axioms lateMark
end Depart
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

