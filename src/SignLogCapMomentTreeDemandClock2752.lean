import SignLogCapMomentHTCouple2752
import SignLogUpperCharge2752
import Uniform2754CallsScan

/-! Physical draw clocks and the recursive ordinary tree budget.
See docs/reduction/SharedTreeDemandClock2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolfCandidate.Match (disc disc_prefix lt_tauH)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.LowerFrames (count)
open Alias29.U2752.LogHeap.Logical (Heap made_none)
open Alias29.U2752.LogHeap.Logical.Upper (Line Front Demand Board line counter)
open Uniform2752.GiveUp.LogRows.Orders (Label)
open Uniform2752.Trees (Shape)
open Uniform2752.Salt (Tape reach)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

/-- At a zero cursor, one more required output forces the next draw inside the ideal clock. -/
theorem front_draw_before_reach {R V : Type} [Fintype R] [DecidableEq R] [Nonempty R]
    {C n t T : ℕ} (rho : Tape C R) (q : Line V) (front : Front q n t [])
    (needed : n < T) (available : n < q.allPairs.length) (limit : q.limit ≤ 2*C)
    (prefixAgreement : (q.past t).length =
      (disc Uniform2752.Salt.same (Uniform2752.Salt.left rho) (Uniform2752.Salt.right rho) t).length) :
    t < reach rho T := by
  have below : t < 2*C := (front.next available).trans_le limit
  obtain ⟨_,used,len,eq⟩ := front
  have drawn : (q.past t).length = n := by rw [eq,List.append_nil,len]
  unfold reach
  apply (lt_tauH _ _ _ _ _).mpr
  constructor
  · have leftLen : (Uniform2752.Salt.left rho).length = C := by simp [Uniform2752.Salt.left]
    have rightLen : (Uniform2752.Salt.right rho).length = C := by simp [Uniform2752.Salt.right]
    rw [leftLen,rightLen]
    omega
  · rw [← prefixAgreement,drawn]
    exact needed

/-- The drawn slot is below its side's share of the ideal alternating clock. -/
theorem next_child_rank_lt {t u : ℕ} (before : t < u) :
    (t % 2 = 0 → t/2 < (u+1)/2) ∧ (t % 2 = 1 → t/2 < u/2) := by
  constructor <;> omega

/-- A pending output forces the current empty frontier to precede a sufficient cutoff. -/
theorem front_before_budget_cut {V : Type} {q : Line V} {n t T c : ℕ}
    (front : Front q n t []) (needed : n < T) (supply : T ≤ (q.past c).length) : t < c := by
  by_contra! atOrPast
  have growth : (q.past c).length ≤ (q.past t).length :=
    (disc_prefix q.test q.left q.right atOrPast).length_le
  obtain ⟨_,used,len,parts⟩ := front
  rw [parts,List.append_nil,len] at growth
  omega

/-- The ordinal at a pending root key lies inside any prefix containing that key. -/
theorem demand_ordinal_lt {V W : Type} {q : Line V} {f : V × V → W} {n T : ℕ}
    {x : W} {xs : List W} (unique : (q.allPairs.map f).Nodup)
    (wanted : Demand q f n (x::xs)) (early : x ∈ (q.allPairs.map f).take T) : n < T := by
  unfold Demand at wanted
  rw [List.map_drop] at wanted
  obtain ⟨tail,eq⟩ := wanted
  have atHead : ((q.allPairs.map f).drop n)[0]? = some x := by simp [← eq]
  rw [List.getElem?_drop,Nat.add_zero] at atHead
  obtain ⟨k,found⟩ := List.mem_iff_getElem?.mp early
  obtain ⟨inTake,_⟩ := List.getElem?_eq_some_iff.mp found
  have kSmall : k < T := inTake.trans_le (List.length_take_le _ _)
  rw [List.getElem?_take_of_lt kSmall] at found
  obtain ⟨_,atN⟩ := List.getElem?_eq_some_iff.mp atHead
  obtain ⟨_,atK⟩ := List.getElem?_eq_some_iff.mp found
  rw [(List.Nodup.getElem_inj_iff unique).mp (atN.trans atK.symm)]
  exact kSmall

/-- The chosen physical child is strictly below its share of the supplied cutoff. -/
theorem priced_supplier_room {l : Layer} {M : ℕ → List Label} {H : Heap} {n T c : ℕ}
    {B : ℕ → ℕ} (board : Board l M H n 0) (sh : Alias29.U2752.LogHeap.Logical.Shape l H none)
    (lo : 1 ≤ H.active) (hi : H.active < count l / 2) (zero : H.top.cur = 0)
    (needed : counter H n 0 H.active < T) (supply : T ≤ ((line l M H.active).past c).length)
    (left : (c+1)/2 ≤ B (2*H.active)) (right : c/2 ≤ B (2*H.active+1)) :
    (H.frame H.supplier).recs.length < B H.supplier := by
  have front := (board.track _ lo hi).zero zero
  have before := front_before_budget_cut front needed supply
  have ranks := next_child_rank_lt before
  have missing : ¬ H.made none H.active := by
    rw [made_none]
    exact fun h => h zero
  have countEq := sh.drawn _ lo hi
  rw [if_neg missing,Nat.add_zero] at countEq
  change (H.frame (H.dr H.active)).recs.length < B H.supplier
  rw [countEq]
  rcases Nat.mod_two_eq_zero_or_one H.top.step with even | odd
  · unfold Heap.supplier
    rw [even,Nat.add_zero]
    exact (ranks.1 even).trans_le left
  · unfold Heap.supplier
    rw [odd]
    exact (ranks.2 odd).trans_le right

theorem reach_mono_budget {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] {C : ℕ}
    (rho : Tape C R) {n T : ℕ} (le : n ≤ T) : reach rho n ≤ reach rho T :=
  Uniform2754.Calls.stop_mono _ _ _ le

/-- Weighted records of the subtree, including its own output count. -/
def subtreeRecordBill (wt : ℕ) : Shape → (List Bool → ℕ) → ℕ
  | .leaf _, records => wt * records []
  | .join _ _ _ a b, records => records [] +
      subtreeRecordBill wt a (fun path => records (false::path)) +
      subtreeRecordBill wt b (fun path => records (true::path))

/-- Each frame respects its assigned output budget, split by the ideal draw clock. -/
def RecordsWithin : (sh : Shape) → ResTree sh → ℕ → (List Bool → ℕ) → Prop
  | .leaf _, _, T, records => records [] ≤ T
  | .join _ _ _ a b, (rho,L,R), T, records =>
      records [] ≤ T ∧
        RecordsWithin a L ((reach rho T+1)/2) (fun path => records (false::path)) ∧
        RecordsWithin b R (reach rho T/2) (fun path => records (true::path))

/-- The parent pays once for each output; `WShape` pays the remaining subtree cost. -/
theorem subtree_record_bill_le (wt : ℕ) (hwt : 1 ≤ wt) :
    ∀ (sh : Shape) (rho : ResTree sh) (T : ℕ) (records : List Bool → ℕ),
      RecordsWithin sh rho T records → subtreeRecordBill wt sh records ≤ T + WShape wt sh rho T
  | .leaf _, _, T, records, within => by
    change wt * records [] ≤ T + (wt-1)*T
    have sum : wt = 1 + (wt-1) := by omega
    calc
      _ ≤ wt*T := Nat.mul_le_mul_left wt within
      _ = _ := by
        conv_lhs => rw [sum,Nat.add_mul,Nat.one_mul]
  | .join _ _ _ a b, (rho,L,R), T, records, within => by
    obtain ⟨here,left,right⟩ := within
    have leftBill := subtree_record_bill_le wt hwt a L _ _ left
    have rightBill := subtree_record_bill_le wt hwt b R _ _ right
    simp only [subtreeRecordBill,WShape]
    omega

/-- The root offers pay separately, so their nonroot record bill is at most `WShape`. -/
theorem root_record_bill_le {wt m C n : ℕ} (hwt : 1 ≤ wt) {a b : Shape}
    (rho : Tape C (Fin (max 1 m))) (L : ResTree a) (R : ResTree b)
    (T : ℕ) (records : List Bool → ℕ)
    (left : RecordsWithin a L ((reach rho T+1)/2) (fun path => records (false::path)))
    (right : RecordsWithin b R (reach rho T/2) (fun path => records (true::path))) :
    subtreeRecordBill wt a (fun path => records (false::path)) +
      subtreeRecordBill wt b (fun path => records (true::path)) ≤
      WShape wt (.join m C n a b) (rho,L,R) T := by
  have leftBill := subtree_record_bill_le wt hwt a L _ _ left
  have rightBill := subtree_record_bill_le wt hwt b R _ _ right
  simp only [WShape]
  omega

#print axioms front_draw_before_reach
#print axioms next_child_rank_lt
#print axioms front_before_budget_cut
#print axioms demand_ordinal_lt
#print axioms priced_supplier_room
#print axioms subtree_record_bill_le
#print axioms root_record_bill_le

end
end Alias29.U2752.LogCap.Price
