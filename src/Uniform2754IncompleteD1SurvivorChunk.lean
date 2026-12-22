import Uniform2754IncompleteD1SurvivorValue

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (Below)
open _root_.Uniform2754.D1.Fresh (survivorWord)
set_option Elab.async false

def Parcel.expandCounts (ph w k : ℕ) (p : Parcel) :=
  {p with word := survivorWord w (maskDict ph p.active).length k p.word}

def Parcel.countValue (ph w count : ℕ) (f : State → ℚ) (p : Parcel) :=
  let ms := maskDict ph p.active
  (p.factor : ℚ) * survivorValue w ms.length count
    (fun j i => f (masked {p.dest with center := j+p.dest.center} (ms.getD i {}))) p.word

def Parcel.atCount (k j : ℕ) (p : Parcel) :=
  {p with factor := k.choose j * p.factor, dest := {p.dest with center := j+p.dest.center}}

theorem Parcel.expandEq {w k b count : ℕ} (pad : k+b ≤ w) (le : k ≤ count)
    (ph : ℕ) (f : State → ℚ) (p : Parcel) (src : Below w (2^b) p.word) :
    countValue ph w count f (expandCounts ph w k p) =
      ∑ j ∈ range k, value ph w f (atCount k j p) := by
  dsimp only [countValue,expandCounts]
  rw [survivorsPadded pad src le,mul_sum]
  apply sum_congr rfl
  intro j _
  dsimp only [value,atCount,rowValue]
  rw [Nat.cast_mul,mul_assoc,mul_left_comm (p.factor : ℚ)]

theorem countListEq {w k b count : ℕ} (pad : k+b ≤ w) (le : k ≤ count)
    (ph : ℕ) (f : State → ℚ) (xs : List Parcel)
    (src : ∀ p ∈ xs, Below w (2^b) p.word) :
    ((xs.map (Parcel.expandCounts ph w k)).map (Parcel.countValue ph w count f)).sum =
      ∑ j ∈ range k, ((xs.map (Parcel.atCount k j)).map (Parcel.value ph w f)).sum := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    rw [Parcel.expandEq pad le ph f p (src p List.mem_cons_self),
      ih (fun q h => src q (List.mem_cons_of_mem _ h))]

#print axioms countListEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
