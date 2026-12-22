import Uniform2754CarrierWordBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

/-- Consume both size entries, including zeros. Their sum is the
number of labels consumed by this visit. -/
def visitFee (v : Visit) (tail : ℕ → Sizes → ℚ) : Sizes → ℚ
  | (_,r)::(_,s)::xs => v.fee 1 true ^ r * v.fee 1 false ^ s * tail (s+r) xs
  | _ => 0

def sortedFee (s : ℕ) (a : Fin 4) (tail : Sizes → ℚ) : ℕ → ℕ → ℕ → Sizes → ℚ
  | 0,_,_ => tail
  | k+1,j,r => visitFee (stampVisit s a j) (fun m => sortedFee s a tail k
      (Hybrid.step j r m) (r-m))

def packetFee (s : ℕ) (a : Fin 4) (tail : Sizes → ℚ) : List ℕ → Sizes → ℚ
  | [] => tail
  | k::ks => visitFee (stampVisit s a k) (fun _ => packetFee s a tail ks)

variable {R : Finset (Fin n)} {X : Stamps (Fin n)} {tail : Sizes → ℚ}

theorem visitFee_eq (v : Visit) (U : Finset (Fin n)) (F : ℕ → Sizes → ℚ)
    (h : F U.card (stType (splitMarks R X)) = stampFees R X) :
    visitFee v F (stType (splitMarks R ((v,U)::X))) = stampFees R ((v,U)::X) := by
  simp only [stType,splitMarks,List.map_cons,visitFee,stampFees,card_sdiff_add_card_inter]
  simp only [stType] at h
  rw [h]

theorem sortedFee_eq (s : ℕ) (a : Fin 4) (j r : ℕ) (us : List (Finset (Fin n)))
    (h : tail (stType (splitMarks R X)) = stampFees R X) :
    sortedFee s a tail us.length j r (stType (splitMarks R (sortedStamps s a j r us ++ X))) =
      stampFees R (sortedStamps s a j r us ++ X) := by
  induction us generalizing j r with
  | nil => exact h
  | cons U us ih =>
    simp only [List.length_cons,sortedFee,sortedStamps,List.cons_append]
    apply visitFee_eq
    exact ih _ _

theorem packetFee_eq (s : ℕ) (a : Fin 4) (us : Hybrid.Packet (Fin n))
    (h : tail (stType (splitMarks R X)) = stampFees R X) :
    packetFee s a tail (us.map Prod.snd) (stType (splitMarks R (packetStamps s a us ++ X))) =
      stampFees R (packetStamps s a us ++ X) := by
  induction us with
  | nil => exact h
  | cons p us ih =>
    obtain ⟨i,k⟩ := p
    simp only [List.map_cons,packetFee,packetStamps,List.cons_append]
    apply visitFee_eq
    exact ih

#print axioms sortedFee_eq
#print axioms packetFee_eq

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
