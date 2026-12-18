import WordProduct
namespace Short2755.Primary.Trio.Track.Block
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
variable {J : Type} [Fintype J] [DecidableEq J]
variable {A : J → Type} [∀ i, Fintype (A i)]
variable (G : ∀ j, A j → Vec) (P : ∀ j, A j → ℚ) (F : ∀ j, A j → Prop)

def outputs (a : ∀ j, A j) := univ.filter fun j => F j (a j)
def specific (S : Finset J) (j : J) (a : A j) :=
  if j∈S ↔ F j a then P j a else 0
def tagged (u : Vec) (b : Signs) (j : J) : Rate :=
  (cdf (G j) (fun a => if ¬F j a then P j a else 0) u b,
   cdf (G j) (fun a => if F j a then P j a else 0) u b)

theorem select (S : Finset J) (a : ∀ j, A j) :
    measure (specific P F S) a = if outputs F a=S then measure P a else 0 := by
  unfold measure specific
  rw [allProduct]
  have eq : (∀ j, j∈S ↔ F j (a j)) ↔ outputs F a=S := by
    rw [eq_comm,Finset.ext_iff]
    simp only [outputs,mem_filter,mem_univ,true_and]
  simp only [eq]

theorem taggedMass (S : Finset J) (u : Vec) (b : Signs) :
    cdf (merge G) (fun a => if outputs F a=S then measure P a else 0) u b =
      if test u b 0 then weight (tagged G P F u b) univ S else 0 := by
  simp_rw [←select]
  rw [productCDF,independent]
  split
  · have e (j : J) : cdf (G j) (specific P F S j) u b =
        if j∈S then (tagged G P F u b j).2 else (tagged G P F u b j).1 := by
      by_cases k : j∈S <;> simp [cdf,specific,tagged,k]
    simp_rw [e]
    rw [prod_ite,weight,show univ.filter (fun j : J => j ∉ S) = univ \ S by ext; simp,
      show univ.filter (fun j : J => j ∈ S) = S by ext; simp]
  · rfl

def outcome (i : ℕ) (a : ∀ j, A j) := if (outputs F a).card=i then measure P a else 0

def threshold (i : ℕ) (u : Vec) (b : Signs) :=
  if test u b 0 then poly ((univ : Finset J).toList.map (tagged G P F u b)) i else 0

theorem counted (i : ℕ) : cdf (merge G) (outcome P F i) = threshold G P F i := by
  funext u b
  have g : cdf (merge G) (outcome P F i) u b =
      ∑ S : Finset J, if S.card=i then
        cdf (merge G) (fun a => if outputs F a=S then measure P a else 0) u b else 0 := by
    simp only [cdf,Finset.ite_sum_zero]
    rw [sum_comm (s:=univ (α:=Finset J))]
    apply sum_congr rfl
    intro a _
    rw [sum_eq_single (outputs F a)]
    · unfold outcome
      split_ifs <;> first | contradiction | rfl
    · intro S _ ne
      simp [Ne.symm ne]
    · simp
  simp_rw [g,taggedMass]
  rw [threshold]
  split
  · rename_i h
    rw [←countCoef _ _ (nodup_toList _),toList_toFinset,coef,powerset_univ]
  · rename_i h
    simp only [ite_self,sum_const_zero]

theorem jointOutput (i : ℕ) (g : Vec → ℚ) :
    (∑ a, outcome P F i a * g (merge G a)) =
      ∑ u ∈ univ.image (merge G), differenceAt (threshold G P F i) u * g u := by
  rw [←counted]
  exact integrate _ _ _
#print axioms jointOutput
end
end Short2755.Primary.Trio.Track.Block
