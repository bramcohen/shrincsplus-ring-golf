import Uniform2754ChainPrefixProofShortSeat
import Alias29ContactsPairRankSlots
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

theorem rejected (g : Status) (o : Option Bool) (q : Choice) (h : ¬ admits c q) :
    shortField b c g o t R q = 0 := by
  unfold admits at h
  simp [shortField,mass16,h]

def cutSpan (i j : ℕ) :=
  if j≤c then exitSpan b.val t i j else 0

def cutCenter :=
  cutSpan b c t 0 0 + cutSpan b c t 0 1 + cutSpan b c t 0 2 + cutSpan b c t 0 3 +
    closeSpan b.val t (2^(3-c)*R) 0

theorem shortInit (h : ∀ i,t i≤cap b.val+1) (j : ℕ) (hj : j<4) :
    shortField b c .centered none t R (.plain (.initial j)) = cutSpan b c t 0 j := by
  rw [cutSpan]
  split
  · rw [trimmed _ _ _ _ _ _ _ (by
      right
      refine ⟨Nat.zero_le _,Or.inr ?_⟩
      simp only [Choice.shape,Run.finalBit];omega)]
    exact startPay b.val t _ false j hj h
  apply rejected
  interval_cases j <;> simp [admits,Choice.shape,Run.atSlot,Event.live,Run.finalBit,Run.first] <;> omega

theorem centerAmount (h : ∀ i,t i≤cap b.val+1) :
    shortBooth b c u (fun _ => false) none .centered none t R = cutCenter b c t R := by
  have p : Paired.menu .centered u b.val =
      [.initial 0,.initial 1,.initial 2,.initial 3,.initial 4] := rfl
  have last : admits c (.plain (.initial 4)) := Or.inr ⟨Nat.zero_le _,Or.inl rfl⟩
  simp only [shortBooth,offers,p,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,cutCenter]
  rw [shortInit b c t R h 0 (by decide),shortInit b c t R h 1 (by decide),
      shortInit b c t R h 2 (by decide),shortInit b c t R h 3 (by decide),
      trimmed b c t R .centered none _ last,startKeep b.val t _ false h]
  simp [add_assoc]

#print axioms centerAmount
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
