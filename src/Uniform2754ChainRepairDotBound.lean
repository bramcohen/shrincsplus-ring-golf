import Uniform2754ChainRepairDigitTest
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

def mode (j : Fin 11) (c a : ℕ) := if a<c then some j else none

def column (x : Option (Fin 11)) (k d i : ℕ) (S : Set4) :=
  ∑ u∈range (k+1),∑ v∈range (d+1),
    (match x with
     | none => select8 (dryRate false S) (wetRate false) k u *
                 select8 (dryRate true S) (wetRate true) d v
     | some j => moment8 k d u v j (flag S)) * live i (u+v)

def pays (x : Option (Fin 11)) (P : Ask) (N k d : ℕ) : StatePrice :=
  match x with
  | none => tolls P N k d
  | some _ => P N (k+d)

def Checked (x : Option (Fin 11)) (k d : ℕ) (W : StatePrice) :=
  ∀ i≤k+d,∀ S : Set4,column x k d i S =
       ∑ M : Set4,if S⊆M then W i M else 0

theorem certifiedDot (j : Fin 11) (c N k d : ℕ) (W : StatePrice)
    (P : Ask) (e : Checked (mode j c (k+d)) k d W) :
    chart j c P N k d=dot (k+d) W (pays (mode j c (k+d)) P N k d) := by
  have u : chart j c P N k d =
      ticketPrice (mode j c (k+d)) (pays (mode j c (k+d)) P N k d) k d := by
    unfold chart mode
    split <;> rfl
  rw [u]
  apply testGrid
  intro i h S
  rw [←e i h S]
  cases mode j c (k+d) with
  | none => exact visitColumn S k d i
  | some r => exact exactColumn S r k d i

def covers (x : Option (Fin 11)) (k : ℕ) (M S : Set4) :=
  match x with
  | none => S⊆M ∧ (0<k → S ≠ univ)
  | some _ => S=M

theorem dotBound (j : Fin 11) (c N k d : ℕ) (W Q : StatePrice)
    (P : Ask) (e : Checked (mode j c (k+d)) k d W)
    (nn : ∀ i≤k+d,∀ M,0≤W i M)
    (u : ∀ i≤k+d,∀ M S,covers (mode j c (k+d)) k M S → P N (k+d) i S ≤ Q i M) :
    chart j c P N k d≤dot (k+d) W Q := by
  rw [certifiedDot j c N k d W P e]
  refine sum_le_sum fun i a => sum_le_sum fun M _ => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp a)
  apply mul_le_mul_of_nonneg_left _ (nn i h M)
  have w := u i h M
  cases r : mode j c (k+d) with
  | some v =>
    rw [r] at w
    exact w M rfl
  | none =>
    rw [r] at w
    simp only [pays,tolls,_root_.Uniform2754.Transition.charge]
    apply Finset.sup'_le
    intro S hS
    simp only [_root_.Uniform2754.Transition.options,mem_filter,mem_powerset] at hS
    exact w S hS
#print axioms dotBound

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

