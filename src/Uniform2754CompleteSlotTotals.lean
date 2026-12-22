import Uniform2754CompleteSlotPacket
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

def sizeTotal (xs : Sizes) := (xs.map Prod.snd).sum

def returnTotal : Sizes → ℕ
  | (_,r)::_::xs => r + returnTotal xs
  | _ => 0

theorem splitCounts (R : Finset (Fin n)) (X : Stamps (Fin n)) :
    sizeTotal (stampSizes R X) = ∑ i, (Hybrid.stamped i X).length ∧
    returnTotal (stampSizes R X) = ∑ i ∈ R, (Hybrid.stamped i X).length := by
  induction X with
  | nil => simp [stampSizes,sizeTotal,stType,splitMarks,Hybrid.stamped,returnTotal]
  | cons p X ih =>
    obtain ⟨v,U⟩ := p
    have e (i : Fin n) : (Hybrid.stamped i ((v,U)::X)).length =
        (if i∈U then 1 else 0) + (Hybrid.stamped i X).length := by
      by_cases h : i∈U <;> simp [Hybrid.stamped,h,Nat.add_comm]
    have sum (V : Finset (Fin n)) : (∑ i ∈ V, if i∈U then 1 else 0) = (U∩V).card := by
      rw [← sum_filter,show V.filter (fun i => i∈U)=U∩V by ext;simp [and_comm],sum_const]
      simp
    simp only [e,sum_add_distrib,sum,inter_univ,← ih.1,← ih.2]
    constructor
    · change (U ∩ R).card + ((U \ R).card + sizeTotal (stampSizes R X)) = _
      rw [← Nat.add_assoc,Nat.add_comm (U ∩ R).card,card_sdiff_add_card_inter]
    rfl

theorem stamped_length (r : Run) (X : List Visit)
    (h : (if r ≠ .dark then 1 else 0) + X.length ≤ 1) :
    X.length = takeBit ((view r X).tags=true) := by
  cases X with
  | nil => unfold view;split_ifs <;> rfl
  | cons v xs =>
    have e : r=.dark := by by_contra ne;simp [ne] at h
    subst r
    by_cases a : v.now <;> simp [view,a,takeBit,Operation.tags] at h ⊢ <;> omega

theorem markCounts {b : Bin n} (ok : b.available g q f d M z) :
    sizeTotal (stType (b.sheet g d)) = (b.Y.stat g d b.M).marks ∧
    returnTotal (stType (b.sheet g d)) = b.M.card := by
  obtain ⟨a,c⟩ := splitCounts b.M (b.Y.sheet g d)
  have v (i : Fin n) := oneVisit ok i
  simp only [Bin.sheet,splitRead,Hybrid.cell,participants,mem_filter,mem_univ,true_and] at v
  constructor
  · refine a.trans ?_
    dsimp only [Colors.Body.stat,summarize]
    refine sum_congr rfl fun i _ => ?_
    have e := stamped_length (b.Y.run i) _ (v i)
    simp only [Colors.Body.sheet,stamped_eq] at e ⊢
    exact e
  refine c.trans ?_
  have h (i : Fin n) (m : i ∈ b.M) : (Hybrid.stamped i (b.Y.sheet g d)).length = 1 := by
    have l := v i
    have u := List.length_pos_iff.mpr (Colors.touched ok i m)
    omega
  rw [sum_congr rfl h,sum_const]
  simp

#print axioms markCounts

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
