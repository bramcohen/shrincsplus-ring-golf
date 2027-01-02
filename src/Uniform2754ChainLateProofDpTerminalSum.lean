import Uniform2754ChainLateProofDpTurns
import Uniform2754ChainLateProofDpBox
import Uniform2754ChainLateProofDpModes
import Uniform2754ChainLateProofDpCrowdFee
import Uniform2754ChainLateProofDpShape
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
open CensusDp
variable {n j t : ℕ} {k : Fin 3}

theorem turn_cover {B : Type} (U : Finset (Sample n j))
    (inj : Set.InjOn (tickets (n:=n) (j:=j)) (↑U))
    (X : Ticket → Prop) (Y : Fin n → Ticket → Prop) (x : Ticket) (y : Bucket n)
    (ht : t < 46) (C : Finset (Fin n)) (eq : X = pathPrefix k x t)
    (lanes : ∀ i ∈ C, Y i = pathPrefix k (y i) t)
    (sub : ∀ d ∈ U, X d.1 ∧ ∀ i, Y i (d.2.1 i))
    (S : Finset B) (turn : B → Bool) (bits : B → Fin n → Bool)
    (cost : B → ℚ) (nn : ∀ s ∈ S, 0 ≤ cost s) (fee : Sample n j → ℚ)
    (hit : ∀ d ∈ U, ∃ s ∈ S, Event.turn d.1 t = turn s ∧
      (∀ i ∈ C, Event.turn (d.2.1 i) t = bits s i) ∧ fee d ≤ cost s) :
    (∑ d ∈ U, fee d * atomMass d) ≤
      boxMass X Y * ((∑ s ∈ S, cost s) * (1/2)^(C.card+1)) := by
  let F := fun s => U.filter fun d => Event.turn d.1 t = turn s ∧
    ∀ i ∈ C, Event.turn (d.2.1 i) t = bits s i
  refine (sum_cover U S F (fun d => fee d * atomMass d)
    (fun s d => cost s * atomMass d) (fun s hs d _ => mul_nonneg (nn s hs) (atom_nn d))
    ?_).trans ?_
  · intro d hd
    obtain ⟨s,hs,hx,hy,le⟩ := hit d hd
    exact ⟨s,hs,mem_filter.mpr ⟨hd,hx,hy⟩,mul_le_mul_of_nonneg_right le (atom_nn d)⟩
  · rw [sum_mul,mul_sum]
    apply sum_le_sum
    intro s hs
    have bound := terminal_box (F s) (inj.mono (show (↑(F s) : Set (Sample n j)) ⊆ ↑U from
      fun _ m => (mem_filter.mp m).1)) (fixedTurn X t (turn s)) (fixLanes Y t C (bits s)) (by
        intro d hd
        obtain ⟨m,hx,hy⟩ := mem_filter.mp hd
        have h := sub d m
        refine ⟨⟨h.1,hx⟩,fun i => ?_⟩
        unfold fixLanes
        split
        · exact ⟨h.2 i,hy i ‹_›⟩
        · exact h.2 i)
    rw [←mul_sum]
    refine (mul_le_mul_of_nonneg_left bound (nn s hs)).trans (le_of_eq ?_)
    unfold boxMass
    rw [prefix_half _ _ ht eq,lanes_half _ _ ht _ lanes,pow_succ (1/2:ℚ) C.card]
    ring

end Ranked
end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
open CensusDp
variable {n j t : ℕ} {k : Fin 3}

variable (U : Finset (Sample n j)) (inj : Set.InjOn (tickets (n:=n) (j:=j)) (↑U))
    (X : Ticket → Prop) (Y : Fin n → Ticket → Prop) (x : Ticket) (y : Bucket n)
    (ht : t < 46) (C : Finset (Fin n)) (eq : X = pathPrefix k x t)
    (sub : ∀ d ∈ U, X d.1 ∧ ∀ i, Y i (d.2.1 i))
    (stay : ∀ d ∈ U, ∀ i ∈ C, Event.turn (d.2.1 i) t = Event.turn d.1 t)
include inj ht eq sub stay

theorem all_stay (lanes : ∀ i ∈ C, Y i = pathPrefix k (y i) t)
    (fee : Sample n j → ℚ) (w : ℚ) (pos : 0 ≤ w) (bound : ∀ d ∈ U, fee d ≤ w) :
    (∑ d ∈ U, fee d * atomMass d) ≤ boxMass X Y * ((1/2)^C.card * w) := by
  have h := turn_cover U inj X Y x y ht C eq lanes sub univ id (fun b _ => b)
    (fun _ => w) (fun _ _ => pos) fee
    (fun d hd => ⟨_,mem_univ _,rfl,stay d hd,bound d hd⟩)
  refine h.trans (le_of_eq ?_)
  rw [Fintype.sum_bool,pow_succ (1/2:ℚ) C.card]
  ring

def tripleBits (i q : Fin n) (s : Bool × Bool × Bool) (l : Fin n) :=
  if l = i then s.2.1 else if l = q then s.2.2 else s.1

theorem pair_stay (i q : Fin n) (ne : i ≠ q) (oi : i ∉ C) (oq : q ∉ C)
    (lanes : ∀ l ∈ insert i (insert q C), Y l = pathPrefix k (y l) t)
    (fee : Sample n j → ℚ) (w : Bool → Bool → Bool → ℚ) (pos : ∀ a b c, 0 ≤ w a b c)
    (bound : ∀ d ∈ U, fee d ≤
      w (Event.turn d.1 t) (Event.turn (d.2.1 i) t) (Event.turn (d.2.1 q) t)) :
    (∑ d ∈ U, fee d * atomMass d) ≤ boxMass X Y *
      ((1/2)^C.card * avg (fun a => avg (fun b => avg (w a b)))) := by
  refine (turn_cover U inj X Y x y ht (insert i (insert q C)) eq lanes sub univ Prod.fst
    (tripleBits i q) (fun s => w s.1 s.2.1 s.2.2) (fun _ _ => pos _ _ _) fee ?_).trans
    (le_of_eq ?_)
  · intro d hd
    refine ⟨(Event.turn d.1 t,Event.turn (d.2.1 i) t,Event.turn (d.2.1 q) t),
      mem_univ _,rfl,?_,bound d hd⟩
    intro l hl
    simp only [mem_insert] at hl
    rcases hl with rfl | rfl | m
    · simp [tripleBits]
    · simp [tripleBits,ne.symm]
    · have li : l ≠ i := by rintro rfl; contradiction
      have lq : l ≠ q := by rintro rfl; contradiction
      simp [tripleBits,li,lq,stay d hd l m]
  · rw [card_insert_of_notMem (by simp [ne,oi]),card_insert_of_notMem oq]
    apply congrArg (boxMass X Y * ·)
    norm_num [avg,Fintype.sum_prod_type,Fintype.sum_bool,pow_succ (1/2:ℚ)]
    ring

end Ranked
end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
open CensusDp
variable {n j : ℕ} {k : Fin 3}

variable (U : Finset (Sample n j)) (inj : Set.InjOn (tickets (n:=n) (j:=j)) (↑U))
    (X : Ticket → Prop) (Y : Fin n → Ticket → Prop) (x : Ticket) (y : Bucket n)
    (ht : j < 46) (C : Finset (Fin n)) (eq : X = pathPrefix k x j)
    (sub : ∀ d ∈ U, X d.1 ∧ ∀ i, Y i (d.2.1 i))
    (stay : ∀ d ∈ U, ∀ i ∈ C, Event.turn (d.2.1 i) j = Event.turn d.1 j)
include inj ht eq sub stay

theorem single_final (lanes : ∀ i ∈ C, Y i = pathPrefix k (y i) j)
    (h : Hist) (live : h.live = C.card) (no : h.pending = false)
    (fee : Sample n j → ℚ) (w : ℚ) (pos : 0 ≤ w) (bound : ∀ d ∈ U, fee d ≤ w) :
    (∑ d ∈ U, fee d * atomMass d) ≤ boxMass X Y * (finalWeight j h * w) := by
  rw [terminal_weight,no,live]
  simpa only [Bool.false_eq_true,if_false,mul_one,one_div,inv_pow] using
    all_stay U inj X Y x y ht C eq sub stay lanes fee w pos bound

theorem paired_final (i q : Fin n) (ne : i ≠ q) (oi : i ∉ C) (oq : q ∉ C)
    (lanes : ∀ l ∈ insert i (insert q C), Y l = pathPrefix k (y l) j)
    (h : Hist) (live : h.live = C.card) (yes : h.pending = true)
    (fee : Sample n j → ℚ) (w : ℚ) (pos : 0 ≤ w) (a : Bool)
    (bound : ∀ d ∈ U, fee d ≤
      (paidPair a (rebated j (j/4*4) j h.flags) (Event.turn d.1 j)
        (Event.turn (d.2.1 i) j) (Event.turn (d.2.1 q) j) : ℚ) * w) :
    (∑ d ∈ U, fee d * atomMass d) ≤ boxMass X Y * (finalWeight j h * w) := by
  let r := rebated j (j/4*4) j h.flags
  refine (pair_stay U inj X Y x y ht C eq sub stay i q ne oi oq lanes fee
    (pairCost a r (fun _ => w)) (fun _ _ _ => mul_nonneg (by positivity) pos) bound).trans
      (le_of_eq ?_)
  rw [pairMean,terminal_weight,yes,if_pos rfl,live]
  change _ = boxMass X Y * (1 / 2 ^ C.card * (if r then 5/4 else 9/2) * w)
  rw [one_div,inv_pow]
  apply congrArg (boxMass X Y * ·)
  cases r <;> norm_num <;> ring

end Ranked
end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

variable (coarse : Bool) (b : Node n j)

theorem terminal_sum (long : 12 ≤ j) (hj : j < 44)
    (e : Sample n j) (he : e ∈ crowd k p coarse b) :
    (∑ d ∈ crowd k p coarse b, sampleFee k j d * carryAt k j b d * atomMass d) ≤
      boxMass b.cell.target b.cell.lane * (finalWeight j b.history * closeCost j e.2.2.2 j) := by
  obtain ⟨u,A,h,desc⟩ := (mem_filter.mp he).2.2 le_rfl
  have shape := shape_of_plan k h.2.1 desc
  let x := rerank k e.1 u.2
  let y := rerankBucket k e.2.1 u
  let U := crowd k p coarse b
  have sub : ∀ d ∈ U, b.cell.target d.1 ∧ ∀ i, b.cell.lane i (d.2.1 i) :=
    fun _ m => (mem_filter.mp m).2.1.1
  have inj := crowd_inj k p coarse b
  have stay := crowd_stay k p coarse b hj
  have ht : j < 46 := by omega
  have same (d : Sample n j) (hd : d ∈ U) :
      sampleFee k j d * carryAt k j b d =
        dayWeight k d.1 d.2.1 d.2.2.1 j * carryAt k j b d * closeCost j e.2.2.2 j := by
    unfold sampleFee paymentAt
    rw [crowd_masks k p coarse b d e hd he,mul_right_comm]
  have pos := close_nn e.2.2.2 j j
  cases pair : b.pair with
  | none =>
    refine single_final U inj _ _ x y ht b.live shape.target sub stay
      (fun i hi => shape.lanes i (mem_union.mpr (.inl hi))) _ shape.live
      (by rw [shape.pend,pair]; rfl) (fun d => sampleFee k j d * carryAt k j b d) _ pos ?_
    intro d hd
    rw [same d hd]
    exact mul_le_of_le_one_left pos (crowd_single k p coarse b pair d hd)
  | some q =>
    let a := Event.turn x (j-1)
    obtain ⟨ne,off⟩ := shape.pair q pair
    have diff : q a ≠ q (!a) := by cases a; exact ne; exact ne.symm
    have lanes : ∀ i ∈ insert (q a) (insert (q (!a)) b.live),
        b.cell.lane i = pathPrefix k (y i) j := by
      intro i hi
      apply shape.lanes
      rw [pair,ordered_set q a]
      simp only [mem_insert,mem_union,mem_singleton] at hi ⊢
      tauto
    refine paired_final U inj _ _ x y ht b.live shape.target sub stay
      _ _ diff (off a) (off (!a)) lanes _ shape.live
      (by rw [shape.pend,pair]; rfl) (fun d => sampleFee k j d * carryAt k j b d) _ pos a ?_
    intro d hd
    rw [same d hd]
    exact mul_le_mul_of_nonneg_right
      (crowd_pair k p coarse b hj x shape.target q pair (j-1) (by omega) d hd) pos

end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
