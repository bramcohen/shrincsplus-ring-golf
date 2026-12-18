import Uniform2754ChainRepairMoment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

open Paths _root_.Alias29.Alphabet
private theorem vecNine : (vec (9:Fin 11).val : Fin 2025 → Word4) = vec 8 := by
  funext b i
  change _root_.Alias29.Alphabet.digit (_root_.Alias29.Alphabet.word last b.val) ((36+i.val)%4)=_root_.Alias29.Alphabet.digit (_root_.Alias29.Alphabet.word last b.val) ((32+i.val)%4)
  rw [show (36+i.val)%4=(32+i.val)%4 by omega]

private theorem vecTen : (vec (10:Fin 11).val : Fin 2025 → Word4) = vec 8 := by
  funext b i
  change _root_.Alias29.Alphabet.digit (_root_.Alias29.Alphabet.word last b.val) ((40+i.val)%4)=_root_.Alias29.Alphabet.digit (_root_.Alias29.Alphabet.word last b.val) ((32+i.val)%4)
  rw [show (40+i.val)%4=(32+i.val)%4 by omega]

def lateValue (g : Fin 2025 → Word4) (P : Ask) (N k d : ℕ) :=
  avg (fun b : Fin 2025 => many (fun fresh f a M => ∑ z∈(lane fresh).toFinset,
    directMass z 1 * avg (fun c : Fin 2025 => f (a+liveBit z) (stripMask (g b) (g c) z M)))
    (P N (k+d)) k d 0 univ)

theorem lateEq (j : Fin 11) (e : j=9 ∨ j=10) (P : Ask) (N k d : ℕ) :
    uniformPrice j P N k d=uniformPrice 8 P N k d := by
  rcases e with rfl | rfl
  · exact congrArg (fun g => lateValue g P N k d) vecNine
  · exact congrArg (fun g => lateValue g P N k d) vecTen

theorem topUp (P Q : Ask) (N k d c : ℕ)
    (le : ∀ i≤k+d,∀ M,P N (k+d) i M ≤ Q N (k+d) i M) :
    uniformPrice 8 P N k d ≤ chart 8 c Q N k d := by
  let A : Finset (Fin (k+d)) := univ
  have ca : A.card=k+d := by simp [A]
  obtain ⟨K,hk,e⟩ := exists_subset_card_eq (show k≤A.card by omega)
  have q (T : Ask) : proposal 32 N A K T=uniformPrice 8 T N k d := by
    have h := quantitative 8 T N hk
    rw [ca,e,show k+d-k=d by omega] at h
    exact h
  rw [←q]
  apply le_trans (b:=proposal 32 N A K Q)
  · apply avgMono
    intro v
    apply sum_le_sum
    intro r m
    apply mul_le_mul_of_nonneg_left _ (sharesNN _ _)
    have h := card_le_card (bothTraced (mem_filter.mp m).1).2
    rw [ca] at h ⊢
    exact le _ h _
  rw [chart]
  split
  · exact (q Q).le
  have h := legacy (s:=32) (.inr rfl) Q N hk
  rw [ca,e,show k+d-k=d by omega] at h
  exact h
#print axioms topUp

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

