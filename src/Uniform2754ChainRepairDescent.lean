import Uniform2754ChainRepairShift
import Uniform2754ChainRepairFormat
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

abbrev TicketTail := ℕ → ℕ → ℚ

def descend (s q z : ℕ) (e : TicketTail) : List (Fin 4) → ℕ → ℕ → ℕ → ℚ
  | [],_,j,l => e j l
  | d::ds,a,j,l =>
      ∑ x∈lines s d (Wide.Repair.quota s q z d a),
        tariffRow (Wide.Repair.cut s d) (Wide.Repair.quota s q z d a) x *
          evolve s x (fun i => descend s q z e ds (a+x.length) (j+x.length) (l+i))

def valued (s q z : ℕ) (e : TicketTail) (ds : List (Fin 4)) (a j l : ℕ) (T : Template) :=
  scriptFee s q z ds a T * evolve s T.flatten (fun i => e (j+T.flatten.length) (l+i))

theorem valuedCons (s q z : ℕ) (e : TicketTail) (d : Fin 4) (ds : List (Fin 4)) (a j l : ℕ)
    (x : List Wide.Ticket) (T : Template) :
    valued s q z e (d::ds) a j l (x::T) =
      tariffRow (Wide.Repair.cut s d) (Wide.Repair.quota s q z d a) x *
        evolve s x (fun i => valued s q z e ds (a+x.length) (j+x.length) (l+i) T) := by
  simp only [valued,scriptFee,List.flatten_cons,List.length_append,evolveAppend,
    evolveScale,Nat.add_assoc,mul_assoc]

theorem pooledTickets (s q z : ℕ) (e : TicketTail) (ds : List (Fin 4)) (a j l : ℕ) :
    (∑ T ∈ scripts s q z ds a,valued s q z e ds a j l T) =
    descend s q z e ds a j l := by
  induction ds generalizing a j l with
  | nil => simp [scripts,valued,scriptFee,evolve,descend]
  | cons d ds ih =>
    rw [scriptSum,descend]
    apply sum_congr rfl
    intro x _
    simp only [valuedCons,←mul_sum]
    rw [←evolveSum s x _ (fun T i => valued s q z e ds (a+x.length) (j+x.length) (l+i) T)]
    simp_rw [ih]

theorem tariffPos (J g : ℕ) (x : List Wide.Ticket) : 0≤tariffRow J g x := by
  induction x generalizing g with
  | nil => exact zero_le_one
  | cons t x ih =>
    rw [tariffRow]
    split
    · exact zero_le_one
    exact mul_nonneg (le_min zero_le_one (by positivity)) (ih _)

theorem scriptPos (s q z : ℕ) (ds : List (Fin 4)) (a : ℕ) (T : Template) :
    0 ≤ scriptFee s q z ds a T := by
  induction ds generalizing a T with
  | nil => cases T with
    | nil => exact zero_le_one
    | cons => exact le_rfl
  | cons d ds ih =>
    cases T with
    | nil => exact le_rfl
    | cons x T => exact mul_nonneg (tariffPos _ _ _) (ih _ _)

theorem scriptUpper (s q z : ℕ) (e : TicketTail) (ds : List (Fin 4)) (a : ℕ) (D : Finset Template)
    (p : ∀ j l,0≤e j l) (ok : ∀ T∈D,script s q z ds a T) :
    (∑ T∈D,valued s q z e ds a 0 0 T) ≤ descend s q z e ds a 0 0 := by
  rw [←pooledTickets]
  exact sum_le_sum_of_subset_of_nonneg (fun T h => scriptMem (ok T h)) fun _ _ _ =>
    mul_nonneg (scriptPos _ _ _ _ _ _) (evolvePos _ _ (fun i => p _ _))
#print axioms scriptUpper
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

