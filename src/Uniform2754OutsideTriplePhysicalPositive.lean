import Uniform2754OutsideTriplePhysicalAdmission
import Uniform2754OrdinaryHistoryPositive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
open Finset Contacts Cover Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

section
variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]
    {M : I → Type} [∀ i,Fintype (M i)]

def localAvg (w : I → A → ℚ) (f : ∀ i,A→M i) (i:I) (b:M i) :=
  avg fun x => if f i x = b then w i x else 0

def sumReports (w : I → A → ℚ) (f : ∀ i,A→M i) (P : (∀ i,M i) → ℚ) :=
  ∑ b : ∀ i,M i,(∏ i,localAvg w f i (b i))*P b

/-- Unlike a common report space, each helper only reports its own remaining tests. -/
theorem separate (w : I → A → ℚ) (f : ∀ i,A → M i) (P : (∀ i,M i) → ℚ) :
    avg (fun a : I → A => (∏ i,w i (a i))*P (fun i => f i (a i))) =
    sumReports w f P := by
  unfold sumReports localAvg
  have row (b : ∀ i,M i) : (∏ i,avg fun x => if f i x=b i then w i x else 0) =
      (∑ a : I → A, ∏ i, if f i (a i)=b i then w i (a i) else 0) / (Fintype.card (I → A):ℚ) := by
    unfold avg
    rw [prod_div_distrib,prod_const,Finset.card_univ,Fintype.card_fun,Nat.cast_pow]
    rw [Fintype.prod_sum (fun i x => if f i x=b i then w i x else 0)]
  simp_rw [row,div_mul_eq_mul_div]
  rw [←sum_div,avg]
  simp_rw [sum_mul]
  rw [sum_comm (s:=univ (α:=∀ i,M i))]
  refine congrArg (fun z : ℚ => z / Fintype.card (I → A)) (sum_congr rfl fun a _ => ?_)
  rw [sum_eq_single (fun i => f i (a i))]
  · simp
  · intro b _ ne
    obtain ⟨i,hi⟩ : ∃ i,f i (a i)≠b i := by
      by_contra! h
      exact ne (funext h).symm
    rw [prod_eq_zero (mem_univ i) (by simp [hi]),zero_mul]
  · simp
end

variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket) (v : Names n)
abbrev Responses (h : Fin n) := ↥(Set.range (check j k r v h))
instance responseFinite (h : Fin n) : Fintype (Responses k j r v h) := Fintype.ofFinite _

def respond (h : Fin n) (x : Ticket) : Responses k j r v h :=
  ⟨check j k r v h x,⟨x,rfl⟩⟩

def mass (h : Fin n) (b : Responses k j r v h) :=
  localAvg (M:=Responses k j r v) (fun i x => Masks.ind (assigned k j r v i x)) (respond k j r v) h b

def pool (b : ∀ h, Responses k j r v h) (u : Probe) := ∃ h,(b h).val u

def amount :=
  sumReports (M:=Responses k j r v) (fun h x => Masks.ind (assigned k j r v h x)) (respond k j r v)
    (fun b => Masks.ind (acceptsProbes j (pool k j r v b)))

theorem amount_eq :
    avg (fun a : Bucket n => Masks.ind (pins j k a r v)) = amount k j r v := by
  unfold amount
  rw [← separate]
  apply congrArg avg
  funext a
  rw [admitted,←Masks.allProduct (fun h => assigned k j r v h (a h))]
  change _ = _ * Masks.ind (acceptsProbes j (gather j k r v a))
  simp only [Masks.ind]
  split_ifs <;> simp_all

theorem mass_nonneg (h : Fin n) (b : Responses k j r v h) :
    0 ≤ mass k j r v h b := by
  unfold mass localAvg avg
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro i _
  simp only [Masks.ind]
  split_ifs <;> norm_num

theorem pin_eq : pinCost j k v = Load.unitCap k * avg (fun r => amount k j r v) := by
  rw [positiveExpansion]
  simp_rw [←expandAt,amount_eq]

def row (l : Fin 44) : Rates := fun b i =>
  if h : 3 ≤ i.val+1 then
    if inRange l then
      ((i.val+1).descFactorial 3:ℚ) * ∑ s : Fin 3,
        Load.unitCap b * avg (fun t => amount b l.val t (s,firstThree h))
    else 0
  else 0

theorem ordered_row (l : Fin 44) : ordered l = row l := by
  funext b i
  simp only [ordered,row,pin_eq]

theorem total_eq : totalOrdered = ∑ l : Fin 44,tableCost (row l) := by
  simp only [totalOrdered,ordered_row]

#print axioms separate
#print axioms mass_nonneg
#print axioms pin_eq
#print axioms total_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
