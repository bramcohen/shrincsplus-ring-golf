import Uniform2754CompleteRankPoly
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

open Paths

abbrev RankDraw (j : Fin 11) := Fin (Paths.radix j.val)

/-- A helper cannot cover any digit in a prescribed subset of the holes. -/
def quiet (j : Fin 11) (D : Finset (Fin 4)) (r : Run) (y x : RankDraw j) :=
  r ≠ .dark → ∀ a ∈ D,
    ¬digitAt j.val y (4*j.val+a.val) <
      (r.atSlot a.val).bid (digitAt j.val y (4*j.val+a.val)) (digitAt j.val x (4*j.val+a.val))

theorem quiet_iff (j : Fin 11) (D : Finset (Fin 4)) (R : Fin n → Run)
    (u : Paired.Row (Fin n) j) :
    D ⊆ (holesRow j R u).toFinset ↔ ∀ i, quiet j D (R i) u.2 (u.1 i) := by
  have all (a : Fin 4) : a ∈ ([0,1,2,3] : List (Fin 4)) := by fin_cases a <;> decide
  constructor
  · intro h i ne a ha
    have e := (List.mem_filter.mp (List.mem_toFinset.mp (h ha))).2
    exact fun b => (of_decide_eq_true e) ⟨i,mem_filter.mpr ⟨mem_univ _,ne⟩,b⟩
  intro h a ha
  refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨all a,decide_eq_true ?_⟩)
  rintro ⟨i,m,b⟩
  exact h i (mem_filter.mp m).2 a ha b

theorem separate {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] (f : I → X → ℚ) :
    avg (fun x : I → X => ∏ i, f i (x i)) = ∏ i, avg (f i) := by
  classical
  simp only [avg,prod_div_distrib,Fintype.prod_sum f,prod_const,card_univ,Fintype.card_fun,
    Nat.cast_pow]

def quietRate (j : Fin 11) (D : Finset (Fin 4)) (y : RankDraw j) (r : Run) :=
  avg (fun x => Contacts.Masks.ind (quiet j D r y x))

theorem quietRate_eq (j : Fin 11) (D : Finset (Fin 4)) (R : Fin n → Run) :
    avg (fun u : Paired.Row (Fin n) j => Contacts.Masks.ind (D ⊆ (holesRow j R u).toFinset)) =
      avg (fun y => ∏ i, quietRate j D y (R i)) := by
  rw [avgProd,Paired.swapAvg (A:=Fin n → RankDraw j) (B:=RankDraw j)]
  apply congrArg avg
  funext y
  simp only [quiet_iff,Contacts.Masks.allProduct]
  exact separate fun i x => Contacts.Masks.ind (quiet j D (R i) y x)

#print axioms quietRate_eq

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
