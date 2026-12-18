import Uniform2754HighSourceOrbitCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 19000

variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket) (B : Ticket → ℕ)
structure Slot where
  t : ℕ
  u : Site

def Slot.hit (v : Slot) (k : Fin 3) (a : Ticket) := (Event.path k a).site v.t=v.u

def Support (key : Key i) (v : Slot) :=
    (∑ x : Ticket,if signature k i y x=key then
      Masks.ind (¬survivor k y x ∧ (Event.path k x).site v.t=v.u) else 0) ≤
    ∑ x : Ticket,if signature k i y x=key then no (survivor k y) x * charge k i y B x else 0

theorem supported (key : Key i) (v : Slot) (lo : 8 ≤ v.t) (hi : v.t≤44)
    (cls : Ticket → ℕ) (slices : ∀ j ∈ (live k i y key).image cls,
      Slice ((live k i y key).filter fun x => cls x=j) B (fun x => (Event.path k x).site v.t=v.u)) :
    Support k i y B key v :=
  chargeBound k i y B key v.t lo hi v.u cls slices

variable (x : Fin n → Key i)

def scheduled (S T : Finset (Fin n)) (v : Fin n → Slot) (j : Fin n) (a : Ticket) :=
  if j∈S then yes (survivor k y) a else if j∈T then
    Masks.ind (¬survivor k y a ∧ (v j).hit k a) else no (survivor k y) a

theorem fixedSlots (S T : Finset (Fin n)) (sub : T ⊆ Sᶜ) (v : Fin n → Slot)
    (ok : ∀ j ∈ T,Support k i y B (x j) (v j)) :
    sectionCost k i y x (fun b => ∏ j,scheduled k y S T v j (b j)) ≤
    sectionCost k i y x (fun b =>
      Masks.ind (survivors (survivor k y) b=S)*(∏ j ∈ T,charge k i y B (b j))) := by
  simp_rw [multiple S T _ _ sub]
  rw [sectionProduct,sectionProduct]
  apply prod_le_prod
  · intro j _
    apply sum_nonneg
    intro a _
    unfold scheduled yes no Masks.ind
    split_ifs <;> norm_num
  intro j _
  by_cases h : j ∈ S
  · simp [scheduled,threeSides,h]
  by_cases f : j ∈ T
  · simpa [Support,scheduled,threeSides,h,f,Slot.hit] using ok j f
  simp [scheduled,threeSides,h,f]

abbrev Schedule (n m : ℕ) := Finset (Fin n) → Fin m.factorial → Fin n → Slot

def routeCost (c m : ℕ) (v : Schedule n m) (b : Bucket n) :=
  Masks.ind ((survivors (survivor k y) b).card=c) *
    ∑ T ∈ ((survivors (survivor k y) b)ᶜ).powersetCard m,
      ∑ l : Fin m.factorial,∏ j ∈ T,Masks.ind ((v T l j).hit k (b j))

theorem scheduleBound (c m : ℕ) (v : Schedule n m)
    (ok : ∀ T : Finset (Fin n),T.card=m → ∀ l,∀ j ∈ T,Support k i y B (x j) (v T l j)) :
    sectionCost k i y x (routeCost k y c m v) ≤
    sectionCost k i y x (weightedCount (survivor k y) (charge k i y B) c m) := by
  let P := survivor k y
  let A := (univ : Finset (Fin n)).powersetCard c
  let F := fun (W : Finset (Fin n) → Fin m.factorial → Fin n → Ticket → ℚ)
      (b : Bucket n) =>
    ∑ S ∈ A,∑ T ∈ (Sᶜ).powersetCard m,∑ l : Fin m.factorial,
      Masks.ind (survivors P b=S)*(∏ j ∈ T,W T l j (b j))
  have fold (W : Finset (Fin n) → Fin m.factorial → Fin n → Ticket → ℚ) (b : Bucket n) :
      F W b = Masks.ind ((survivors P b).card=c) *
        ∑ T ∈ ((survivors P b)ᶜ).powersetCard m,
          ∑ l : Fin m.factorial,∏ j ∈ T,W T l j (b j) := by
    unfold F
    by_cases h : (survivors P b).card=c
    · have g : survivors P b ∈ A := mem_powersetCard.mpr ⟨subset_univ _,h⟩
      rw [sum_eq_single_of_mem (survivors P b) g]
      · simp [Masks.ind,h]
      intro s _ ns
      simp [Masks.ind,Ne.symm ns]
    have g : ∀ s ∈ A,survivors P b≠s := by
      intro s u e
      exact h ((congrArg Finset.card e).trans (mem_powersetCard.mp u).2)
    rw [sum_eq_zero (fun s u => by simp [Masks.ind,g s u])]
    simp [Masks.ind,h]
  have first : routeCost k y c m v=F (fun T l j z => Masks.ind ((v T l j).hit k z)) :=
    funext fun b => (fold (fun T l j z => Masks.ind ((v T l j).hit k z)) b).symm
  have second : weightedCount (n:=n) P (charge k i y B) c m=F (fun _ _ _ => charge k i y B) := by
    funext b
    rw [fold]
    simp [weightedCount,←mul_sum,mul_assoc]
  rw [first,second]
  unfold sectionCost F
  rw [sum_comm,sum_comm (s:=group k i y x)]
  apply sum_le_sum
  intro S _
  rw [sum_comm,sum_comm (s:=group k i y x)]
  apply sum_le_sum
  intro T h
  rw [sum_comm,sum_comm (s:=group k i y x)]
  apply sum_le_sum
  intro l _
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
  have z := fixedSlots k i y B x S T sub (v T l) (ok T sz l)
  refine le_trans (le_of_eq ?_) z
  unfold sectionCost
  apply sum_congr rfl
  intro b _
  have w := multiple S T P (fun _ => 1) sub b
  simp only [prod_const_one,mul_one] at w
  rw [w]
  have q : (∏ j ∈ T,Masks.ind ((v T l j).hit k (b j))) =
      ∏ j,if j∈T then Masks.ind ((v T l j).hit k (b j)) else 1 := by
    rw [←prod_subset (subset_univ T)
      (f:=fun j => if j∈T then Masks.ind ((v T l j).hit k (b j)) else 1)
      (by intro j _ hj;exact if_neg hj)]
    exact prod_congr rfl fun j hj => by rw [if_pos hj]
  rw [q,←prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases t : j∈T
  · simp [scheduled,threeSides,t,mem_compl.mp (sub t),no,Masks.ind,P]
    by_cases hp : survivor k y (b j) <;> simp [hp]
  simp [scheduled,threeSides,t,P]
  split <;> rfl
#print axioms scheduleBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
