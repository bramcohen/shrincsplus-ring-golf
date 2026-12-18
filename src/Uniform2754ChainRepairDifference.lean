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

def flags : Set4 ≃ Masks.Mask where
  toFun := flag
  invFun m := univ.filter fun j => m j
  left_inv S := by ext j;simp [flag]
  right_inv m := by funext j;simp [flag]
theorem flagDegree (S : Set4) : degree4 (flag S)=S.card :=
  congrArg Finset.card (flags.left_inv S)

theorem differences (S : Set4) (f : ℕ → ℚ) :
    (∑ T ∈ S.powerset,delta8 f T.card) = f S.card := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [delta8]
  | @insert i S h ih =>
    rw [sum_powerset_insert h,card_insert_of_notMem h,ih]
    have e : (∑ T ∈ S.powerset,delta8 f (insert i T).card) =
        ∑ T ∈ S.powerset,delta8 (fun n => f (n+1)-f n) T.card := by
      refine sum_congr rfl fun T hb => ?_
      rw [card_insert_of_notMem (fun hi => h (mem_powerset.mp hb hi)),delta8]
    rw [e,ih]
    ring

theorem diffCost (x : StatePrice) (i : ℕ) (p : ℕ → ℚ) (h : ∀ S, x i S=p S.card)
    (S : Set4) (t : ℕ) (ht : S.card ≤ t) : offsets x t i S=delta8 p S.card := by
  induction t generalizing S with
  | zero =>
    obtain rfl := card_eq_zero.mp (show S.card=0 from by omega)
    simp [offsets,h,delta8]
  | succ t ih =>
    simp only [offsets,h]
    rw [←differences S p,sub_eq_iff_eq_add,add_comm,←sum_erase_add _
       (fun T : Set4 => delta8 p T.card) (mem_powerset.mpr (Subset.refl S))]
    apply congrArg (· + delta8 p S.card)
    refine sum_congr rfl fun T e => ?_
    obtain ⟨ne,v⟩ := mem_erase.mp e
    have smaller := card_lt_card (show T⊂S from
      ⟨mem_powerset.mp v,fun l => ne (Subset.antisymm (mem_powerset.mp v) l)⟩)
    exact (ih _ (by omega)).symm

theorem deltaSum {I : Type} (u : Finset I) (g : I → ℕ → ℚ) (d : ℕ) :
    delta8 (fun n => ∑ i∈u,g i n) d=∑ i∈u,delta8 (g i) d := by
  induction d generalizing g with
  | zero => rfl
  | succ d ih =>
    rw [delta8]
    simp_rw [←sum_sub_distrib]
    exact ih (fun i n => g i (n+1)-g i n)

theorem deltaMul (c : ℚ) (g : ℕ → ℚ) (d : ℕ) :
    delta8 (fun n => c * g n) d=c * delta8 g d := by
  induction d generalizing g with
  | zero => rfl
  | succ d ih =>
    rw [delta8]
    simp_rw [←mul_sub]
    exact ih (fun n => g (n+1)-g n)

theorem deltaTwice (g : ℕ → ℚ) (a b : ℕ) :
    delta8 (fun m => delta8 (fun n => g (m+n)) b) a = delta8 g (a+b) := by
  induction b generalizing g with
  | zero => simp [delta8]
  | succ b ih =>
    simp only [delta8,←Nat.add_assoc]
    exact ih (fun n => g (n+1)-g n)
#print axioms diffCost

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

