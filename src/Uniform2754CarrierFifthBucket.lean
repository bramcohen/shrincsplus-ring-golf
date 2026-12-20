import Uniform2754CarrierFifthScale
import Uniform2754CarrierFifthShape

/-! At a fixed physical shape the sum over center counts selects
one rank. A bucket sums the paths with the requested three indices. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
open Finset _root_.Uniform2754.CarrierRawMenu
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierAccept
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierSupply
noncomputable section
set_option maxHeartbeats 2000000

def bucketMass (i : ℕ) (w : Block) (r : Bundle) :=
  if w.opened=r.a ∧ w.survivors=i then
    (r.weights w.k : ℚ) * bucket r.words w.marks w.early w.returns
  else 0

theorem bucket_nn (i : ℕ) (w : Block) (r : Bundle) : 0 ≤ bucketMass i w r := by
  unfold bucketMass
  split <;> positivity

theorem fixed (i k : ℕ) (r : Bundle) (w : Block) (hk : k ≤ r.a) (ws : List ℕ) :
    pathMass r i k ws (shapeOf w) =
      if k=w.k ∧ w.opened=r.a ∧ w.survivors=i then
        (r.weights k : ℚ) * (if indices ws = (w.marks,w.early,w.returns)
          then ((ws.map fee).prod : ℚ) else 0)
      else 0 := by
  have eq : shapeOf (r.block i k ws) = shapeOf w ↔
      (k=w.k ∧ w.opened=r.a ∧ w.survivors=i) ∧ indices ws = (w.marks,w.early,w.returns) := by
    simp only [shapeOf,Bundle.block,Prod.ext_iff,Block.opened]
    constructor
    · rintro ⟨h1,h2,h3,h4,h5,h6⟩
      exact ⟨⟨h1,by omega,h3.symm⟩,h4,h5,h6⟩
    · rintro ⟨⟨h1,h2,h3⟩,h4,h5,h6⟩
      exact ⟨h1,by omega,h3.symm,h4,h5,h6⟩
  simp only [pathMass,eq,ite_and,mul_ite,mul_zero]
  rfl

theorem bucket_eq (i : ℕ) (r : Bundle) (w : Block) :
    bundleMass i r (shapeOf w) = bucketMass i w r := by
  have one (k : ℕ) (hk : k ∈ range (r.a+1)) :
      (r.words.map fun ws => pathMass r i k ws (shapeOf w)).sum =
        if w.k=k then bucketMass i w r else 0 := by
    simp only [fixed i k r w (Nat.le_of_lt_succ (mem_range.mp hk))]
    unfold bucketMass bucket
    induction r.words with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,Nat.cast_add]
      by_cases eq : w.k=k
      · subst k
        split_ifs <;> simp_all [mul_add]
      · simp [eq,Ne.symm eq]
  rw [bundleMass,sum_congr rfl one,sum_ite_eq]
  split
  · rfl
  · rename_i miss
    simp only [mem_range] at miss
    rw [bucketMass,if_neg (by unfold Block.opened; omega)]

def quote (rs : List Bundle) (i : ℕ) (σ : Shape) :=
  (rs.map (bucketMass i (unitOf σ))).sum

theorem quote_nn (rs : List Bundle) (i : ℕ) (σ : Shape) : 0 ≤ quote rs i σ := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  exact bucket_nn _ _ _

theorem quote_le (A : Finset Shape) (rs : List Bundle) (i t d : ℕ) :
    (∑ σ ∈ A, rate i t d σ * quote rs i σ) ≤ raw rs i t d := by
  apply shape_sum A _ rs (fun r σ => bucketMass i (unitOf σ) r)
  intro r _
  simp only [← bucket_eq]
  exact bundle_le A i t d r

#print axioms quote_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
