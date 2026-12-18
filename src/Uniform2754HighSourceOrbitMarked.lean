import Uniform2754HighSourceOrbitPopulation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 19000

variable {n : ℕ} (S T : Finset (Fin n))
def threeSides (hot cold active : Ticket → ℚ) (j : Fin n) :=
  if j ∈ S then hot else if j ∈ T then active else cold

def threeTerms (n c m : ℕ) : List Test → (Ticket → ℚ) → (Ticket → ℚ) → (Ticket → ℚ) → ℚ
  | [],a,b,d => (avg a)^c*((avg b)^(n-c-m)*(avg d)^m)
  | f::L,a,b,d => threeTerms n c m L a b d -
      threeTerms n c m L (guarded f a) (guarded f b) (guarded f d)

theorem threeKinds (d : T ⊆ Sᶜ) (L : List Test) (a b m : Ticket → ℚ) :
    cost L (threeSides S T a b m)=threeTerms n S.card T.card L a b m := by
  induction L generalizing a b m with
  | nil =>
    rw [cost,threeTerms,←prod_mul_prod_compl S,←prod_sdiff d]
    have x : (∏ j ∈ S,avg (threeSides S T a b m j))=(avg a)^S.card := by
      rw [←prod_const]
      exact prod_congr rfl fun j h => by simp [threeSides,h]
    have y : (∏ j ∈ Sᶜ \ T,avg (threeSides S T a b m j))=(avg b)^(Sᶜ \ T).card := by
      rw [←prod_const]
      apply prod_congr rfl
      intro j h
      obtain ⟨u,v⟩ := mem_sdiff.mp h
      simp [threeSides,mem_compl.mp u,v]
    have z : (∏ j ∈ T,avg (threeSides S T a b m j))=(avg m)^T.card := by
      rw [←prod_const]
      exact prod_congr rfl fun j h => by simp [threeSides,mem_compl.mp (d h),h]
    rw [x,y,z,card_sdiff_of_subset d,card_compl,Fintype.card_fin]
  | cons f L ih =>
    have eq : mask f (threeSides S T a b m) =
        threeSides S T (guarded f a) (guarded f b) (guarded f m) := by
      funext j z
      unfold mask threeSides guarded
      split_ifs <;> rfl
    rw [cost,threeTerms,eq,ih,ih]

variable (P : Test) (Q : Ticket → ℚ)
theorem multiple (d : T ⊆ Sᶜ) (b : Bucket n) :
    Masks.ind (survivors P b=S)*(∏ j ∈ T,Q (b j)) =
    ∏ j,threeSides S T (yes P) (no P) (fun a => no P a * Q a) j (b j) := by
  have q : (∏ j ∈ T,Q (b j))=(∏ j,if j∈T then Q (b j) else 1) := by
    rw [←prod_subset (subset_univ T)
      (f:=fun j => if j∈T then Q (b j) else 1) (by intro j _ h;exact if_neg h)]
    exact prod_congr rfl fun j h => by rw [if_pos h]
  rw [indicator,q,←prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases h : j∈T
  · simp [threeSides,chooseSide,h,mem_compl.mp (d h)]
  simp [threeSides,chooseSide,h]

def weightedCount (c m : ℕ) (b : Bucket n) :=
  Masks.ind ((survivors P b).card=c) * m.factorial *
    ∑ T ∈ ((survivors P b)ᶜ).powersetCard m,∏ j ∈ T,Q (b j)

def occupiedCost (c m : ℕ) (L : List Test) (b : Bucket n) :=
  Masks.ind (passed L b)*weightedCount P Q c m b

theorem aggregate (n c m : ℕ) (L : List Test) :
    avg (occupiedCost (n:=n) P Q c m L)=
      n.choose c * ((n-c).descFactorial m:ℚ) *
        threeTerms n c m L (yes P) (no P) (fun a => no P a * Q a) := by
  let A := (univ : Finset (Fin n)).powersetCard c
  let W := fun (S T : Finset (Fin n)) (b : Bucket n) =>
    Masks.ind (passed L b)*(Masks.ind (survivors P b=S)*(∏ j ∈ T,Q (b j)))
  have eq (b : Bucket n) : occupiedCost P Q c m L b =
      (m.factorial:ℚ)*∑ S ∈ A,∑ T ∈ (Sᶜ).powersetCard m,W S T b := by
    by_cases h : (survivors P b).card=c
    · have g : survivors P b ∈ A := mem_powersetCard.mpr ⟨subset_univ _,h⟩
      rw [sum_eq_single_of_mem (survivors P b) g]
      · simp only [W,occupiedCost,weightedCount,Masks.ind,if_pos h,if_true,one_mul,←mul_sum]
        ring
      intro s _ ns
      exact sum_eq_zero fun T _ => by simp [W,Masks.ind,Ne.symm ns]
    have g : ∀ s ∈ A,survivors P b≠s := by
      intro s u e
      exact h ((congrArg Finset.card e).trans (mem_powersetCard.mp u).2)
    rw [sum_eq_zero (fun s u => sum_eq_zero fun T _ => by simp [W,Masks.ind,g s u])]
    simp [occupiedCost,weightedCount,Masks.ind,h]
  let z := threeTerms n c m L (yes P) (no P) (fun a => no P a * Q a)
  have a : ∀ S ∈ A,avg (fun b => ∑ T ∈ (Sᶜ).powersetCard m,W S T b) =
      (n-c).choose m * z := by
    intro s hs
    have u := (mem_powersetCard.mp hs).2
    rw [avgFinite]
    have each : ∀ T ∈ (sᶜ).powersetCard m,avg (W s T) = z := by
      intro t ht
      obtain ⟨l,v⟩ := mem_powersetCard.mp ht
      unfold W z
      simp_rw [multiple s t P Q l]
      rw [calculate,threeKinds s t l,u,v]
    rw [sum_congr rfl each,sum_const,nsmul_eq_mul,card_powersetCard,card_compl,
      Fintype.card_fin,u]
  rw [show occupiedCost (n:=n) P Q c m L = _ from funext eq,avgMultiple,avgFinite,
    sum_congr rfl a,sum_const,nsmul_eq_mul]
  unfold A z
  rw [card_powersetCard,card_univ,Fintype.card_fin,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  ring
#print axioms aggregate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
