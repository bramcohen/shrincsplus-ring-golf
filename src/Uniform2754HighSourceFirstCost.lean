import Uniform2754HighSourceProducer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem constantPrice (n m : ℕ) (c : ℚ) :
    orderedCost (univ : Finset (Fin n)) (fun _ => c) m = n.descFactorial m * c^m := by
  have w (S : Finset (Fin n)) (h : S ∈ (univ : Finset (Fin n)).powersetCard m) :
      ∏ _ ∈ S, c = c^m := by rw [prod_const,(mem_powersetCard.mp h).2]
  rw [orderedCost,subsetCost,sum_congr rfl w,sum_const,nsmul_eq_mul,card_powersetCard,
    card_univ,Fintype.card_fin,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_assoc]

variable (k : Fin 3) (n h m : ℕ)

theorem firstCase (x : Ticket) (hh : h≤11) (short : h≤10 ∨ m≤11) :
    probability (bySize k x 0 h m (fun a : Bucket n => directMiss k a x)) ≤
      (templates h m).card *
        (probability (fun a : Bucket (n-m) => directMiss k a x) *
          (n.descFactorial m * (1/2048:ℚ)^m)) := by
  rw [←constantPrice]
  apply bySizeBound k x _ (probNN _) _ _ hh short _ (fun _ => by norm_num)
  intro b xs _ e len
  have card : (owners xs).card=m := by
    have g := menuCode e hh (by omega)
    exact (mem_powersetCard.mp g.2.1).2.trans len
  let P := fun a => matchesAt k (Event.path k x) 0 (heads xs a)
  have cost (a : Fin n) (ha : a∈owners xs) : probability (P a) ≤ 1/2048 := by
    have g := (Cover.Band.Trail.after _ e _ (headSpec a ha).1).1
    have t : (heads xs a).i<h := g.1
    exact firstMarker k x _ g.2.1 g.2.2.1 (by omega)
  have q := firstAssignment k (owners xs) x P cost
  rw [card,mul_comm] at q
  rw [prod_const,card]
  refine le_trans ?_ q
  apply probMono
  intro z hit
  exact ⟨hit.1,((shapeIff (w:=Event.path k x) (i:=0) k z e hh).mp hit.2).1⟩

def firstBySize (h m : ℕ) : Occurrence := fun k n b x =>
  deepAt 0 k n b x ∧ ∃ xs, realization k x 0 h b xs ∧ xs.length=m

theorem firstGeometry (hh : h≤11) (short : h≤10 ∨ m≤11) :
    occurrenceCost (firstBySize h m) k n ≤ Load.unitCap k *
      ((templates h m).card * (initialRate topHist 8 (Event.width k) (n-m) 0 1 *
        (n.descFactorial m * (1/2048:ℚ)^m))) := by
  have eq : initialRate topHist 8 (Event.width k) (n-m) 0 1 =
      avg (fun x => probability (fun a : Bucket (n-m) => directMiss k a x)) := by
    rw [←orderedEq]
    simp [ordered,marked,weight,probability]
  rw [targetCost,eq]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  rw [mul_comm (avg _),←avgTimes,←avgTimes]
  apply avgMono
  intro x
  rw [mul_comm _ (probability _)]
  refine le_trans ?_ (firstCase k n h m x hh short)
  apply probMono
  exact fun b z => ⟨z.1.2.2.1,z.2⟩
#print axioms firstGeometry
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
