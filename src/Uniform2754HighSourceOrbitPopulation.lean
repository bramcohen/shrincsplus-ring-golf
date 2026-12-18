import Uniform2754HighSourceOrbitDualRim
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 19000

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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
