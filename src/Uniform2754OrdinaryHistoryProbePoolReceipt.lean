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
section
section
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
end

variable {X I N : Type} {p : X → Path} {w : Path} {q : Vector11}

theorem bLow (a : BidRow I p w q) : 0 ≤ a.b := by
  let t : SampleIndex := ⟨⟨[false,false,false,false],(memWords _ _).mpr rfl⟩,
    ⟨[false,false,false,false],(memWords _ _).mpr rfl⟩,(false,false,⟨0,⟨0,by decide⟩⟩),0,0⟩
  exact (a.asBlend t).positive

theorem enough (L : List (BidRow I p w q)) (h : restReady L) :
    ∀ a ∈ L,12*a.b ≤ a.M := by
  induction L with
  | nil => simp
  | cons a L ih =>
    intro g hg
    rcases List.mem_cons.mp hg with eq|e
    · subst g
      have l : (12:ℚ) ≤ 32+6*((L.length+1:ℕ):ℚ) := by
        linarith [Nat.cast_nonneg (α:=ℚ) (L.length+1)]
      exact (mul_le_mul_of_nonneg_right l (bLow a)).trans h.1
    exact ih h.2 g e

def reserve (a : BidRow I p w q) (L : List (BidRow I p w q)) := a.bump 12 :: prepare L

theorem untouched (v : Vector11 → ℚ) (L : List (BidRow I p w q))
    (f : List (Blend.Draw X Vector11) → ℚ) : draws v (prepare L) f=draws v L f := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih => simp only [prepare,draws,ih];rfl

theorem samePrice (v : Vector11 → ℚ) (a : BidRow I p w q) (L : List (BidRow I p w q))
    (f : List (Blend.Draw X Vector11) → ℚ) : draws v (reserve a L) f=draws v (a::L) f := by
  simp only [reserve,draws,untouched]
  rfl

theorem dynamic [Fintype N] [DecidableEq N] (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : BidRow I p w q)
    (L : List (BidRow I p w q))
    (size : Fintype.card N + (a::L).length ≤ 78) :
    (∑ z : SampleIndex × (N → Rim.Draw Vector11), (scale 0 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool C,draws v (a::L)
        (fun y => if Center.suffix (routed (futureRouting q) z.1)
          (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (target (futureTargets w q) z.1) x y then 1 else 0)) ≤
      (∏ i,(C i).M) * Signed.mix (((reserve a L).map fees).map unspent)
        (positiveParts 0 (RimArithmetic.transfer (Fintype.card N))) 0 := by
  have cost : ∀ g ∈ reserve a L,12*g.b ≤ g.M := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl|e
    · rw [bumpB,bumpMass];exact le_max_right _ _
    exact enough _ (prepared L) g e
  have z := charge v tot low left right C (a.bump 12) (prepare L) (prepared L) cost
    (by rw [List.length_cons,count]; exact size)
  simp_rw [←samePrice v a L]
  exact z
end

variable {X I N : Type} {p : X → Path} {w : Path} {q : Vector11}

def receiptRest : List (BidRow I p w q) → List (ℚ × ℚ)
  | [] => []
  | a::L => (max a.M ((32+6*((L.length+1:ℕ):ℚ))*a.b),a.b) :: receiptRest L

def receipt (a : BidRow I p w q) (L : List (BidRow I p w q)) :=
  (max a.M (12*a.b),a.b) :: receiptRest L

theorem exposed (a : BidRow I p w q) (k : ℚ) :
    unspent (fees (a.bump k))=(max a.M (k*a.b),a.b) := by
  simp only [unspent,fees,bumpMass,bumpB,sub_add_cancel]

theorem recordedRest (L : List (BidRow I p w q)) :
    ((prepare L).map fees).map unspent = receiptRest L := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [prepare,List.map_cons,List.map_cons,exposed,ih,receiptRest]

theorem recordedFees (a : BidRow I p w q) (L : List (BidRow I p w q)) :
    ((reserve a L).map fees).map unspent = receipt a L := by
  rw [reserve,List.map_cons,List.map_cons,exposed,recordedRest,receipt]

theorem price [Fintype N] [DecidableEq N] (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : BidRow I p w q)
    (L : List (BidRow I p w q))
    (size : Fintype.card N + (a::L).length ≤ 78) :
    (∑ z : SampleIndex × (N → Rim.Draw Vector11), (scale 0 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool C,draws v (a::L)
        (fun y => if Center.suffix (routed (futureRouting q) z.1)
          (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (target (futureTargets w q) z.1) x y then 1 else 0)) ≤
      (∏ i,(C i).M) * Signed.mix (receipt a L)
        (positiveParts 0 (RimArithmetic.transfer (Fintype.card N))) 0 := by
  rw [←recordedFees]
  exact dynamic v tot low left right C a L size
end BidRow
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
