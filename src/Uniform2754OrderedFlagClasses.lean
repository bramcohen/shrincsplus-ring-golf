import Uniform2754OrderedCheckFuture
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

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

def flagAt (w : Contacts.Path) (s : ℕ) (x : Fin n → Seed) : Fin n → Bool :=
  fun i => live (play (x i)) w s

theorem classifiedSeeds (h : B ≤ 44) (dates : calendar s bs) (before : s ≤ 36)
    (ok : ∀ i,stable (S i)) (V : Finset (Fin n → Bool))
    (flags : ∀ x∈Fintype.piFinset S,flagAt (goal B t) s x∈V) :
    seedAverage s (goal B t) S ≤ ∑ H∈V,guardedAverage t S (allEvent univ s B q f bs H) := by
  unfold seedAverage guardedAverage
  rw [←sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [seedMean]
  simp only [refreshMean ok]
  rw [←sumAvg8]
  apply avgMono
  intro b
  rw [←sumAvg8]
  apply avgMono
  intro v
  rw [sum_comm (s:=V)]
  apply sum_le_sum
  intro x hx
  let H := flagAt (goal B t) s x
  refine le_trans ?_ (single_le_sum (f:=fun J => Contacts.Masks.ind
    (allEvent univ s B q f bs J (refresh v b,Coins.shift b t,shifts b x)))
    (fun _ _ => by unfold Contacts.Masks.ind;split <;> norm_num) (flags x hx))
  have liveAt (i : Fin n) : H i=live (play (shifts b x i)) (goal B (Coins.shift b t)) s :=
    (mirrorLive before (sameSeed (x i) (fstBits (b.2 i))) (sameGoal t (fstBits b.1) h)).symm
  unfold Contacts.Masks.ind
  split
  next check =>
    rw [if_pos (checkedEvent dates before liveAt (physicalCheck h check))]
  split <;> norm_num
#print axioms classifiedSeeds

def liveLanes (a : Lanes n) : Fin n → Bool := fun i => decide (a i=.centered)

theorem sumByLanes (A : Finset (Lanes n)) (V : Finset (Fin n → Bool))
    (covers : ∀ a∈A,liveLanes a ∈ V) (cost : Lanes n → ℚ) :
    (∑ H∈V,∑ a∈A.filter (fun a => liveLanes a=H),cost a) = ∑ a∈A,cost a := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  simp [covers a ha]
#print axioms sumByLanes
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
