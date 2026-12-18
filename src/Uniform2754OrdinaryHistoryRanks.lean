import Uniform2754OrdinaryHistoryLinked
import Alias29ContactsPairSigns
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths Batch _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000

variable {H : Type} [Fintype H] [DecidableEq H]

theorem productAvg {G : Type} [Fintype G] (f : H → G → ℚ) :
    avg (fun z : H → G => ∏ j, f j (z j)) = ∏ j, avg (f j) := by
  simp only [avg,Fintype.card_fun,Nat.cast_pow,prod_div_distrib,prod_const,card_univ]
  rw [Fintype.prod_sum]

def maskOf (b : Fin 11) (r : H → Choice) (x : Row H b) : Paired.Mask :=
  univ.filter fun i => ¬hitDigit b.val r x.1 x.2 i

def coeff (b : Fin 11) (r : H → Choice) (m : Paired.Mask) :=
  avg (fun a : Fin (radix b.val) =>
    ∑ y : Masks.Mask, orientation m y *
      ∏ j, avg (fun c => Masks.ind (offerAt b.val ((r j).run.atom 1) c ≤ testRank b.val a y)))

theorem coeffEq (b : Fin 11) (r : H → Choice) (m : Paired.Mask) :
    avg (fun x : Row H b => Masks.ind (maskOf b r x = m)) = coeff b r m := by
  have eq (x : Row H b) : maskOf b r x = m ↔ matchesMask b.val m r x.1 x.2 := by
    simp only [maskOf,Finset.ext_iff,mem_filter,mem_univ,true_and,matchesMask]
    exact forall_congr' fun _ => by tauto
  rw [avgProd,swapAvg,coeff]
  simp_rw [eq,signedMask,avgSeries,avgTimes,←productAvg]

theorem reduce (b : Fin 11) (r : H → Choice) (f : Paired.Mask → ℚ) :
    avg (fun x : Row H b => f (maskOf b r x)) = ∑ m, coeff b r m * f m := by
  simp_rw [←coeffEq,←avgRight,←avgSeries]
  apply congrArg avg
  funext x
  simp [Masks.ind]

def selectByMask (q z : ℕ) (r : H → Run) (m : Paired.Mask) : Finset (Plan H × ℚ) :=
  let fallback : Finset (Plan H × ℚ) := {(fun _ => none,1)}
  match firstLoss (fun i => i ∈ m) [0,1,2,3] with
  | none => fallback
  | some d =>
    if 0 < invoice q z 32 d (used r) then
      offers (depth 32 d (used r)) (invoice q z 32 d (used r)) r d
    else fallback

theorem maskChoices (q z : ℕ) (r : H → Run) (x : Row H 8) :
    (fractional q z r x).choices =
      selectByMask q z r (maskOf 8 (fun j => .plain (r j)) x) := by
  have eq : (fun i => i ∈ maskOf 8 (fun j => .plain (r j)) x) = deficient r 8 x := by
    funext i
    simp [maskOf,deficient]
  unfold selectByMask
  rw [eq]
  unfold fractional
  dsimp only
  split
  · rename_i e
    simp [e,grant]
  · rename_i d e
    by_cases h : 0 < invoice q z 32 d (used r) <;> simp [e,h,slot,grant]

def byMask (u q z : ℕ) (T : ℕ → ℕ → ℚ) (d : Fin 4) (r : H → Choice)
    (g : H → Status) (b : H → Run) (m : Paired.Mask) :=
  max 0 (∑ i ∈ initial q z d r b,∑ e ∈ selectByMask q z b m, (i.2 * e.2) *
    pairCost (plainAfter g 8 b (fun _ => true)) u (i.1,e.1) T)

theorem ranked (u q z : ℕ) (T : ℕ → ℕ → ℚ) (d : Fin 4) (r : H → Choice)
    (g : H → Status) (b : H → Run) :
    avg (fun x => pairPrice u T d r g (fractional q z b x)) =
    ∑ m, coeff 8 (fun j => .plain (b j)) m * byMask u q z T d r g b m := by
  rw [←reduce]
  simp only [pairPrice,maskChoices,byMask]

theorem rawSize (n : ℕ) :
    (available 16 8 (fun _ : Fin n => Status.pending)).card = 19^n := by
  rw [available,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  exact congrArg (fun m : ℕ => m^n) (by decide +kernel :
    (Paired.menu Status.pending 16 8).toFinset.card = 19)

#print axioms rawSize
#print axioms ranked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
