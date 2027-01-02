import Uniform2754OrdinaryHistoryAdmission
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


section
variable {A I M : Type} [Fintype A] [Fintype I] [DecidableEq I] [Fintype M]

def massAt (w : I → A → ℚ) (f : A → M) (i : I) (m : M) : ℚ :=
  avg fun x => if f x=m then w i x else 0

theorem disintegrate (w : I → A → ℚ) (f : A → M) (P : (I → M) → ℚ) :
    avg (fun a : I → A => (∏ i,w i (a i))*P (f ∘ a)) =
    ∑ b : I → M,(∏ i,massAt w f i (b i))*P b := by
  have row (b : I → M) : (∏ i,massAt w f i (b i)) =
      (∑ a : I → A, ∏ i, if f (a i)=b i then w i (a i) else 0) / (Fintype.card (I → A):ℚ) := by
    unfold massAt avg
    rw [prod_div_distrib,prod_const,Finset.card_univ,Fintype.card_fun,Nat.cast_pow]
    rw [Fintype.prod_sum (fun i x => if f x=b i then w i x else 0)]
  simp_rw [row,div_mul_eq_mul_div]
  rw [←sum_div,avg]
  simp_rw [sum_mul]
  rw [sum_comm (s:=univ (α:=I → M))]
  refine congrArg (fun z : ℚ => z / Fintype.card (I → A)) (sum_congr rfl fun a _ => ?_)
  rw [sum_eq_single (f ∘ a)]
  · simp
  · intro b _ ne
    obtain ⟨i,hi⟩ : ∃ i,f (a i)≠b i := by
      by_contra! h
      exact ne (funext h).symm
    rw [prod_eq_zero (mem_univ i) (by simp [hi]),zero_mul]
  · simp
end

variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket)
abbrev Report := ↥(Set.range (probe k j r))
instance reports : Fintype (Report k j r) := Fintype.ofFinite _

def report (x : Ticket) : Report k j r :=
  ⟨probe k j r x,⟨x,rfl⟩⟩

def localMass (v : Names n) (h : Fin n) (m : Report k j r) :=
  massAt (fun i x => Masks.ind (assigned k j r v i x)) (report k j r) h m

def pooling (b : Fin n → Report k j r) (u : Probe) := ∃ h,(b h).val u

def billAt (v : Names n) :=
  ∑ b : Fin n → Report k j r,(∏ h,localMass k j r v h (b h)) *
    Masks.ind (acceptsProbes j (pooling k j r b))

theorem expandAt (v : Names n) :
    avg (fun a : Bucket n => Masks.ind (pins j k a r v)) = billAt k j r v := by
  unfold billAt localMass
  rw [←disintegrate (fun i x => Masks.ind (assigned k j r v i x)) (report k j r)
    (fun b => Masks.ind (acceptsProbes j (pooling k j r b)))]
  apply congrArg avg
  funext a
  rw [admission,←Masks.allProduct (fun i => assigned k j r v i (a i))]
  change _ = _ * Masks.ind (acceptsProbes j (collect k j r a))
  simp only [Masks.ind]
  split_ifs <;> simp_all

theorem positiveExpansion (v : Names n) : pinCost j k v =
    Load.unitCap k * avg (fun r => billAt k j r v) := by
  simp_rw [←expandAt]
  unfold pinCost
  rw [avgTimes]
  apply congrArg (fun z => Load.unitCap k * z)
  unfold avg
  rw [←sum_div,←sum_div,sum_comm]
  ring

theorem nonnegMass (v : Names n) (h : Fin n) (m : Report k j r) :
    0 ≤ localMass k j r v h m := by
  unfold localMass massAt avg
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro i _
  simp only [Masks.ind]
  split_ifs <;> norm_num
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
