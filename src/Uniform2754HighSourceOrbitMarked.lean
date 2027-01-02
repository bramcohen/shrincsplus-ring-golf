import Uniform2754HighSourceOrbitDualRim
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 19000
section
variable {n : ℕ} (S : Finset (Fin n)) (P : Test)
def survivors (b : Bucket n) := univ.filter fun j => P (b j)

def chooseSide (hot cold : Ticket → ℚ) (j : Fin n) := if j ∈ S then hot else cold

def guarded (f : Test) (w : Ticket → ℚ) (x : Ticket) := w x * Masks.ind (¬f x)

def refineCount (n k : ℕ) : List Test → (Ticket → ℚ) → (Ticket → ℚ) → ℚ
  | [],hot,cold => (avg hot)^k*(avg cold)^(n-k)
  | f::L,hot,cold => refineCount n k L hot cold-refineCount n k L (guarded f hot) (guarded f cold)

theorem twoKinds (L : List Test) (hot cold : Ticket → ℚ) :
    cost L (chooseSide S hot cold)=refineCount n S.card L hot cold := by
  induction L generalizing hot cold with
  | nil =>
    rw [cost,refineCount,←prod_mul_prod_compl S]
    have a : (∏ j ∈ S,avg (chooseSide S hot cold j))=(avg hot)^S.card := by
      rw [←prod_const]
      exact prod_congr rfl fun j h => by simp [chooseSide,h]
    have b : (∏ j ∈ Sᶜ,avg (chooseSide S hot cold j))=(avg cold)^(Sᶜ.card) := by
      rw [←prod_const]
      exact prod_congr rfl fun j h => by simp [chooseSide,mem_compl.mp h]
    rw [a,b,card_compl,Fintype.card_fin]
  | cons f L ih =>
    have eq : mask f (chooseSide S hot cold) =
        chooseSide S (guarded f hot) (guarded f cold) := by
      funext j z
      by_cases h : j∈S <;> simp [chooseSide,mask,guarded,h]
    rw [cost,refineCount,eq,ih,ih]

def yes (x : Ticket) := Masks.ind (P x)
def no (x : Ticket) := Masks.ind (¬P x)

theorem indicator (b : Bucket n) :
    Masks.ind (survivors P b=S) = ∏ j,chooseSide S (yes P) (no P) j (b j) := by
  by_cases h : survivors P b=S
  · rw [show Masks.ind (survivors P b=S)=1 from if_pos h]
    symm
    apply prod_eq_one
    intro j _
    rw [←h]
    by_cases a : P (b j) <;> simp [chooseSide,yes,no,survivors,Masks.ind,a]
  rw [show Masks.ind (survivors P b=S)=0 from if_neg h]
  by_contra z
  apply h
  ext j
  simp only [survivors,mem_filter,mem_univ,true_and]
  by_cases p : P (b j) <;> by_cases m : j∈S
  · exact iff_of_true p m
  · exact False.elim (z (prod_eq_zero (mem_univ j) (by simp [chooseSide,m,no,Masks.ind,p])).symm)
  · exact False.elim (z (prod_eq_zero (mem_univ j) (by simp [chooseSide,m,yes,Masks.ind,p])).symm)
  exact iff_of_false p m

theorem byCount (L : List Test) (n c : ℕ) :
    avg (fun b : Bucket n => Masks.ind (passed L b)*Masks.ind ((survivors P b).card=c)) =
      n.choose c * refineCount n c L (yes P) (no P) := by
  let A := (univ : Finset (Fin n)).powersetCard c
  have eq (b : Bucket n) : Masks.ind ((survivors P b).card=c)=
      ∑ s ∈ A,Masks.ind (survivors P b=s) := by
    by_cases h : (survivors P b).card=c
    · have m : survivors P b ∈ A := mem_powersetCard.mpr ⟨subset_univ _,h⟩
      rw [sum_eq_single_of_mem (survivors P b) m]
      · simp [Masks.ind,h]
      intro s _ ne
      exact if_neg (Ne.symm ne)
    rw [sum_eq_zero]
    · exact if_neg h
    intro s t
    exact if_neg (show survivors P b≠s from fun q => h ((congrArg Finset.card q).trans (mem_powersetCard.mp t).2))
  simp_rw [eq,mul_sum,indicator]
  rw [avgFinite]
  have e : ∀ s ∈ A,avg (fun b : Bucket n => Masks.ind (passed L b)*
      ∏ j,chooseSide s (yes P) (no P) j (b j))=refineCount n c L (yes P) (no P) := by
    intro s m
    rw [calculate,twoKinds,(mem_powersetCard.mp m).2]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
  simp [A,card_powersetCard]

theorem firstByCount (k : Fin 3) (y : Ticket) (i : ℕ) (hi : i<44) (n c : ℕ) :
    avg (fun b : Bucket n =>
      Masks.ind (First (Event.tapes k b) (Event.path k y) (Event.digits ∘ b) (Event.digits y) i) *
      Masks.ind ((survivors P b).card=c)) =
      n.choose c * (refineCount n c (allTests k y i) (yes P) (no P) -
        refineCount n c (allTests k y (i+1)) (yes P) (no P)) := by
  simp_rw [firstDiff k y _ i hi,sub_mul]
  rw [mul_sub,←byCount,←byCount]
  unfold avg
  rw [sum_sub_distrib,sub_div]
#print axioms firstByCount
end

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
