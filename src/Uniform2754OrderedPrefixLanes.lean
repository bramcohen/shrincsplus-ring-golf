import Uniform2754OrderedPrefixMarkers
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

namespace OrderedPrefix

open Seam.PhysicalSum
abbrev Fees := Lane → ℚ

def move (r : Fees) (T : Rolling.Table) (p : Rolling.Census) :=
  ∑ l ∈ ({.centered,.a,.b,.c,.d,.none} : Finset Lane), r l * T (bump l p)

def collect : List Fees → Rolling.Table → Rolling.Table
  | [], T => T
  | r::rs, T => collect rs (move r T)

def mixedSum {n : ℕ} (r : Fin n → Fees) (T : Rolling.Table) :=
  ∑ a ∈ states n, (∏ i, r i (a i)) * T (census a)

theorem collect_eq {n : ℕ} (r : Fin n → Fees) (T : Rolling.Table) :
    mixedSum r T = collect (List.ofFn r) T (start 0 0 0 0) := by
  induction n generalizing T with
  | zero => simp [mixedSum,states,collect,census,start]
  | succ n ih =>
    rw [List.ofFn_succ,collect,← ih]
    unfold mixedSum states
    rw [axes,sum_comm]
    apply sum_congr rfl
    intro a _
    rw [move,mul_sum]
    apply sum_congr rfl
    intro l _
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,bumpCensus]
    ring

theorem commute (r u : Fees) (T : Rolling.Table) :
    move r (move u T) = move u (move r T) := by
  funext p
  simp only [move,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [bump,Nat.add_left_comm]
  ring

theorem collect_perm {xs ys : List Fees} (h : xs.Perm ys) (T : Rolling.Table) :
    collect xs T = collect ys T := by
  induction h generalizing T with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap a b xs => simp only [collect,commute a b]
  | trans _ _ ih jh => exact (ih T).trans (jh T)

theorem collect_append (xs ys : List Fees) (T : Rolling.Table) :
    collect (xs ++ ys) T = collect ys (collect xs T) := by
  induction xs generalizing T with
  | nil => rfl
  | cons _ _ ih => exact ih _

def centerFee : Fees := fun l => if l = .centered then 1 else 0
def abcFee : Fees := fun l => if l = .a ∨ l = .b ∨ l = .c then 1 else 0
def dFee : Fees := fun l => if l = .none then 1 else if l = .d then 1/2048 else 0
def markFee (lag : ℕ) (r : Marker) : Fees := fun l =>
  if l = .none then 1 else if l = .b then charge r (lag+4)
  else if l = .c then charge r (lag+8) else if l = .d then charge r (lag+12) else 0

theorem centers (n k : ℕ) (T : Rolling.Table) :
    collect (List.replicate n centerFee) T (start k 0 0 0) = T (start (n+k) 0 0 0) := by
  induction n generalizing T with
  | zero => simp [collect]
  | succ n ih =>
    rw [List.replicate_succ,collect,ih]
    simp [move,centerFee,bump,start,takeBit,Nat.add_comm,Nat.add_assoc]

theorem ordinary (f : ℕ) (T : Rolling.Table) :
    collect (List.replicate f abcFee) T = assignABC f T := by
  induction f generalizing T with
  | zero => rfl
  | succ f ih =>
    have e : move abcFee T = nextABC T := by
      funext p
      simp [move,abcFee,nextABC,add_assoc]
    rw [List.replicate_succ,collect,e,ih,assignABC]

theorem marked (rs : List Marker) (lag k : ℕ) (T : Rolling.Table) :
    collect (rs.map (markFee lag)) T (start k 0 0 0) =
      visit lag rs (fun i j l => T (start k i j l)) := by
  induction rs generalizing T with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,collect,ih,visit]
    simp only [visit_eq]
    generalize polynomial lag rs = xs
    induction xs with
    | nil => simp [evaluate]
    | cons z zs h =>
      simp only [evaluate,List.map_cons,List.sum_cons] at *
      rw [h]
      simp [move,markFee,bump,start,takeBit,Nat.add_comm]
      ring


private def bin (n : ℕ) (F : ℕ → ℚ) :=
  ∑ d ∈ range (n+1), (n.choose d : ℚ) / 2048^d * F d

private theorem bin_step (n : ℕ) (F : ℕ → ℚ) :
    bin (n+1) F = bin n (fun d => 1/2048 * F (d+1) + F d) := by
  have e : bin n F = (∑ d ∈ range (n+1),
      (n.choose (d+1) : ℚ) / 2048^(d+1) * F (d+1)) + F 0 := by
    have z := sum_range_succ' (fun d => (n.choose d : ℚ) / 2048^d * F d) (n+1)
    rw [sum_range_succ] at z
    simpa [bin,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)] using z
  have split : bin n (fun d => 1/2048 * F (d+1) + F d) =
      bin n (fun d => 1/2048 * F (d+1)) + bin n F := by
    simp only [bin,mul_add,sum_add_distrib]
  rw [split,e,← add_assoc]
  unfold bin
  rw [sum_range_succ',←sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun d _ => ?_
    rw [Nat.choose_succ_succ,Nat.cast_add,pow_succ]
    ring
  · simp

theorem parked (n k i j l : ℕ) (T : Rolling.Table) :
    collect (List.replicate n dFee) T (start k i j l) =
      ∑ d ∈ range (n+1), (n.choose d : ℚ) / 2048^d * T (start k i j (d+l)) := by
  change _ = bin n (fun d => T (start k i j (d+l)))
  induction n generalizing T with
  | zero => simp [bin,collect]
  | succ n ih =>
    rw [List.replicate_succ,collect,ih,bin_step]
    apply congrArg (bin n)
    funext d
    simp [move,dFee,bump,start,takeBit,Nat.add_comm,Nat.add_assoc]

def schedule (H k f lag : ℕ) (rs : List Marker) :=
  List.replicate f abcFee ++ List.replicate (H-k-rs.length-f) dFee ++
    rs.map (markFee lag) ++ List.replicate k centerFee

theorem mixedSum_eq {H : ℕ} (k f lag : ℕ) (rs : List Marker) (r : Fin H → Fees)
    (hr : (List.ofFn r).Perm (schedule H k f lag rs)) (T : Rolling.Table) :
    mixedSum r T = visit lag rs (sideRow T H k rs.length f) := by
  rw [collect_eq,collect_perm hr,schedule,collect_append,centers,Nat.add_zero,
    collect_append,marked,collect_append,ordinary]
  apply congrArg (visit lag rs)
  funext i j l
  exact parked _ _ _ _ _ _

#print axioms mixedSum_eq
end OrderedPrefix
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
