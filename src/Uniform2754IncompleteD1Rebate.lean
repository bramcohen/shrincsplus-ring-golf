import Uniform2754IncompleteD1ReleaseFee
import Uniform2754IncompletePrefixDecodedFee
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open Layout
variable {q : ℕ}

/-- Labels whose final release earned a rebate pay the high rate directly.
All other releases retain their prior fee in the trace weight. -/
def baseLane (j r : ℕ) (paid : Bool) : ℚ :=
  if paid then 8 else baseFee (j+1) r

def releaseLane (j r : ℕ) (center : Prop) (off : ℤ) (paid : Bool) : ℚ :=
  if paid ∨ r = 0 ∨ (r = j+1 ∧ center) then 1 else priorFee off

theorem baseLaneTier (j r : ℕ) (paid : Bool) :
    baseLane j r paid = 1 ∨ baseLane j r paid = 2 ∨ baseLane j r paid = 4 ∨
      baseLane j r paid = 8 := by
  unfold baseLane baseFee
  dsimp only
  split_ifs <;> norm_num

theorem releaseLarge (j r : ℕ) (center : Prop) (off : ℤ) (paid : Bool) :
    1 ≤ releaseLane j r center off paid := by
  unfold releaseLane priorFee
  split_ifs <;> norm_num

theorem laneBound (j r : ℕ) (center : Prop) (off : ℤ) (paid : Bool) :
    (if r = j+1 ∧ center then (2:ℚ) else if r = 0 then 1
      else baseFee (j+1) r * priorFee off) ≤
      releaseLane j r center off paid * baseLane j r paid := by
  have hb : baseFee (j+1) r = 1 ∨ baseFee (j+1) r = 2 := by
    unfold baseFee
    dsimp only
    split <;> simp
  have hc : baseFee (j+1) (j+1) = 2 := by
    unfold baseFee
    dsimp only
    split <;> omega
  unfold releaseLane baseLane
  by_cases e : r = j+1 ∧ center
  · rw [if_pos e,if_pos (Or.inr (Or.inr e)),e.1,hc]
    cases paid <;> norm_num
  rw [if_neg e]
  by_cases z : r = 0
  · rw [if_pos z,if_pos (Or.inr (Or.inl z))]
    rcases hb with h|h <;> cases paid <;> norm_num [h]
  rw [if_neg z]
  cases paid with
  | false => simp [z,e,mul_comm]
  | true =>
    have hp : priorFee off ≤ 4 := by unfold priorFee; split_ifs <;> decide
    have h : (priorFee off : ℚ) ≤ 4 := by exact_mod_cast hp
    rcases hb with v|v <;> norm_num [v] <;> linarith

def extras (k : Fin 3) (j : ℕ) (x : Ticket) (y : Bucket q) (r : Fin q → ℕ)
    (paid : Fin q → Bool) (a : Fin q) :=
  releaseLane j (r a) (Stopped.centered k x y a (j+1)) (siteGap k x (y a) (r a)) (paid a)

theorem decodedRelease (k : Fin 3) (j : ℕ) (x : Ticket) (y : Bucket q) (r : Fin q → ℕ)
    (paid : Fin q → Bool) (d : ℕ) :
    orderedCost univ (decodedRate k j x y r) d ≤
      (∏ a, extras k j x y r paid a) *
        (Layout.counts univ (fun a => baseLane j (r a) (paid a))).vector d := by
  refine releasedProfile _ _ _ ?_ (fun a => baseLaneTier _ _ _)
    (fun a => releaseLarge _ _ _ _ _) (fun a => laneBound _ _ _ _ _) d
  intro a
  split_ifs <;> positivity

#print axioms decodedRelease

def firstDate (j : ℕ) := j/4*4 - (if j%4 < 2 then 12 else 8)

theorem baseWindow (j r : ℕ) :
    baseFee (j+1) r = if firstDate j < r then 2 else 1 := by
  unfold baseFee firstDate
  dsimp only
  split_ifs <;> omega

def recentSet (j : ℕ) (r : Fin q → ℕ) := univ.filter fun i => firstDate j < r i

def summary (q c h : ℕ) : RateCounts := ⟨q-c,c-h,0,h⟩

theorem baseSummary (j : ℕ) (r : Fin q → ℕ) (s : Finset (Fin q))
    (hs : s ⊆ recentSet j r) :
    Layout.counts univ (fun i => baseLane j (r i) (decide (i ∈ s))) =
      summary q (recentSet j r).card s.card := by
  let f (i : Fin q) := baseLane j (r i) (decide (i ∈ s))
  have value (i : Fin q) : f i =
      if i ∈ s then 8 else if i ∈ recentSet j r then 2 else 1 := by
    simp only [f,baseLane,decide_eq_true_eq,baseWindow,recentSet,mem_filter,mem_univ,true_and]
    split_ifs <;> norm_num
  have one : univ.filter (fun i => f i = 1) = univ \ recentSet j r := by
    ext i
    simp only [mem_filter,mem_sdiff,mem_univ,true_and,value]
    by_cases e : i ∈ s
    · simp [e,hs e]
    simp [e]
  have two : univ.filter (fun i => f i = 2) = recentSet j r \ s := by
    ext i
    simp only [mem_filter,mem_sdiff,mem_univ,true_and,value]
    by_cases e : i ∈ s <;> simp [e]
  have four : univ.filter (fun i => f i = 4) = ∅ := by
    ext i
    simp only [mem_filter,mem_univ,true_and,value,notMem_empty,iff_false]
    split_ifs <;> norm_num
  have eight : univ.filter (fun i => f i = 8) = s := by
    ext i
    simp only [mem_filter,mem_univ,true_and,value]
    split_ifs <;> norm_num <;> assumption
  change Layout.counts univ f = _
  rw [Layout.counts,one,two,four,eight,card_sdiff_of_subset hs,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_empty]
  rfl

#print axioms baseSummary
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
