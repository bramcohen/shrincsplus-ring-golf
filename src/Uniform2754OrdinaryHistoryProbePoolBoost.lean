import Uniform2754OrdinaryHistoryProbePoolOwnerBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


namespace BidRow
variable {X I : Type} {p : X → Path} {w : Path} {q : Vector11}

def paid (a : BidRow I p w q) := ∑ i ∈ a.choices,a.pay i
def bump (a : BidRow I p w q) (k : ℚ) : BidRow I p w q :=
  { a with
    mass := fun i => a.mass i + max 0 (k*a.b-a.M) / a.paid
    major := fun i => (a.major i).trans (le_add_of_nonneg_right
      (div_nonneg (le_max_left _ _) (sum_nonneg a.low))) }

theorem bumpMass (a : BidRow I p w q) (k : ℚ) :
    (a.bump k).M=max a.M (k*a.b) := by
  have more : (a.bump k).M = a.M + a.paid*(max 0 (k*a.b-a.M)/a.paid) := by
    simp only [M,bump,mul_add,sum_add_distrib,paid,sum_mul]
  rw [more]
  by_cases h : a.paid=0
  · have e : ∀ i ∈ a.choices,a.pay i=0 := (sum_eq_zero_iff_of_nonneg a.low).mp h
    have em : a.M=0 := sum_eq_zero fun i hi => by rw [e i hi,zero_mul]
    have eb : a.b=0 := sum_eq_zero fun i hi => by rw [e i hi,zero_mul]
    simp [em,eb,h]
  rw [mul_div_cancel₀ _ h]
  rcases le_total (k*a.b) a.M with l|l
  · rw [max_eq_left l,max_eq_left (sub_nonpos.mpr l),add_zero]
  rw [max_eq_right l,max_eq_right (sub_nonneg.mpr l),add_comm,sub_add_cancel]

theorem bumpB (a : BidRow I p w q) (k : ℚ) : (a.bump k).b=a.b := rfl

def prepare : List (BidRow I p w q) → List (BidRow I p w q)
  | [] => []
  | a::L => a.bump (32+6*((L.length+1:ℕ):ℚ)) :: prepare L

theorem count (L : List (BidRow I p w q)) : (prepare L).length=L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [prepare,List.length_cons,ih]

theorem prepared (L : List (BidRow I p w q)) : restReady (prepare L) := by
  induction L with
  | nil => trivial
  | cons a L ih =>
    rw [prepare,restReady,count,bumpB,bumpMass]
    exact ⟨le_max_right _ _,ih⟩

#print axioms bumpMass
#print axioms prepared
end BidRow
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
