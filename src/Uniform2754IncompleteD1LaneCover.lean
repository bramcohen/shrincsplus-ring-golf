import Uniform2754IncompleteD1ChildCover
import Uniform2754IncompleteD1ActionSums

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {r : Row} {s : State} {B : Finset (Fin n)} {d : Fin n → ℕ}
variable {V : Frame n j → Prop} {w : ℚ}

theorem childCover.guard (P : Prop) [Decidable P] {D : Demand n j} {cost : Budget}
    (h : P → childCover t V D cost) :
    childCover t V (fun x y b => P ∧ D x y b) (fun f => if P then cost f else 0) := by
  by_cases p : P
  · simpa only [p,true_and,if_true] using h p
  exact childCover.empty (by simp [p]) (by simp [p])

variable (price : Price) (m : Marks) (next : ℕ) (a b : Bool)

theorem directCover (inv : Inventory r t s B d) (nn : 0 ≤ w) (D : Fin n → Demand n j)
    (each : oldEnough r t a 9 = true → ∀ i ∈ candidates r t B d a,
      childCover t V (D i) (fun f => w * directCost price r t f s m next a
        (point r.width t 2049 (d i == 0)) (point r.width t 1024 (d i == 0)))) :
    childCover t V (fun x y tr => oldEnough r t a 9 = true ∧
      ∃ i ∈ candidates r t B d a, D i x y tr)
      (fun f => w * directPart price r t f s m next a) := by
  by_cases age : oldEnough r t a 9 = true
  · refine (childCover.collect _ D _ (each age)).weaken (fun _ _ _ h => h.2) ?_
    intro f hf
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (directSum price f m next a inv hf age) nn
  exact childCover.empty (by simp [age]) (by simp [directPart,age])

def doubleCharge (r : Row) (t : ℕ) (s : State) (d : Fin n → ℕ)
    (i u : Fin n) (f : State → ℚ) :=
  (point r.width (t+1) 1024 (d i == 0) : ℚ) / unit *
    ((point r.width (t+1) 1023 (d u == 0) : ℚ) / unit) *
    actionValue price r t f s m (doubleMove s next a b)

theorem doubleCover (inv : Inventory r t s B d) (nn : 0 ≤ w)
    (D : Fin n → Fin n → Demand n j)
    (each : oldEnough r t b 8 = true → ∀ i ∈ candidates r t B d a,
      ∀ u ∈ (candidates r t B d b).erase i, childCover t V (D i u)
        (fun f => w * doubleCharge price m next a b r t s d i u f)) :
    childCover t V (fun x y tr => oldEnough r t b 8 = true ∧
      ∃ i ∈ candidates r t B d a, ∃ u ∈ (candidates r t B d b).erase i, D i u x y tr)
      (fun f => w * doublePart price r t f s m next a b) := by
  by_cases allow : oldEnough r t b 8 = true ∧ 0 < secondSlots r s a b
  · have one (i : Fin n) (hi : i ∈ candidates r t B d a) :=
      childCover.collect _ (D i) _ (each allow.1 i hi)
    refine (childCover.collect _ _ _ one).weaken (fun _ _ _ h => h.2) ?_
    intro f hf
    simp only [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (doubleSum price f m next a b inv hf allow.1 allow.2) nn
  apply childCover.empty
  · rintro _ _ _ ⟨age,i,hi,u,hu,_⟩
    apply allow
    exact ⟨age,(restSize inv hi b) ▸ card_pos.mpr ⟨u,hu⟩⟩
  simp [doublePart,allow]

#print axioms directCover
#print axioms doubleCover
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
