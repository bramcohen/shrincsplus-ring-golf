import Uniform2752LargeFirstProduct
import Uniform2752LargeFirstOrders

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Rank

variable {X L : Type} [DecidableEq L] {n : ℕ}

theorem read_summary (f : Fin n → X → Run) (w : Fin n → X) :
    (∀ a, a ∈ (readRuns f w).miss ↔ ∀ i, a ∈ (f i (w i)).miss) ∧
    (readRuns f w).count = ∑ i, (f i (w i)).carry.toNat := by
  induction n with
  | zero => simp [readRuns]
  | succ n ih =>
    obtain ⟨mem,cnt⟩ := ih (fun i => f i.succ) (fun i => w i.succ)
    constructor
    · intro a
      rw [readRuns,attach,mem_inter,mem,Fin.forall_fin_succ]
    · rw [readRuns,attach,Fin.sum_univ_succ,cnt]

theorem tally_labels (f : Fin n → X → Run) (w : Fin n → X)
    (g : Fin n → L) (inj : Function.Injective g) (S H : Finset L)
    (eq : univ.image g = S) (M : L → Miss)
    (hm : ∀ i, (f i (w i)).miss = M (g i))
    (hc : ∀ i, (f i (w i)).carry = true ↔ g i ∈ H) :
    (∀ a, a ∈ (readRuns f w).miss ↔ ∀ l ∈ S, a ∈ M l) ∧
    (readRuns f w).count = (S ∩ H).card := by
  obtain ⟨mem,cnt⟩ := read_summary f w
  constructor
  · intro a
    rw [mem,← eq]
    simp only [hm,forall_mem_image,mem_univ,true_implies]
  · have h (i : Fin n) : (f i (w i)).carry.toNat = if g i ∈ H then 1 else 0 := by
      by_cases e : g i ∈ H
      · rw [(hc i).mpr e,if_pos e]; rfl
      · rw [Bool.eq_false_iff.mpr (mt (hc i).mp e),if_neg e]; rfl
    rw [cnt,← eq]
    have setEq : univ.image g ∩ H = (univ.filter fun i => g i ∈ H).image g := by
      ext l
      simp only [mem_inter,mem_image,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨⟨i,rfl⟩,hi⟩
        exact ⟨i,hi,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,rfl⟩,hi⟩
    rw [setEq,card_image_of_injective _ inj]
    simp only [h,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

end Rank

namespace Rank
open Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)

def dirs (k : Fin 3) (z : Fin 11) (x : Ticket) (i : Fin 4) :=
  (Event.path k x).dir (4*z.val+i.val)

def drawOf (k : Fin 3) (z : Fin 11) (x : Ticket) : Draw (Paths.radix z.val) :=
  ⟨(Paths.splitRanks x.2).1 z, dirs k z x⟩

def missedBy (k : Fin 3) (z : Fin 11) (r x : Ticket) :=
  misses (centered k z r x) (following k z r x) (ticketDigits z r) (ticketDigits z x)

theorem ticket_read (k : Fin 3) (z : Fin 11) (r x : Ticket) (u : Fin 5)
    (start : liveAt (Event.path k x) (Event.path k r) (4*z.val) u.val)
    (arr : 0 < u.val → ¬ liveAt (Event.path k x) (Event.path k r) (4*z.val) (u.val-1)) :
    let a := readDraw (digitsAt z) (ticketDigits z r) (dirs k z r) u (drawOf k z x)
    a.miss = missedBy k z r x ∧
      (a.carry = true ↔ liveAt (Event.path k x) (Event.path k r) (4*z.val) 4) := by
  let A := Event.path k x
  let W := Event.path k r
  let s := 4*z.val
  have before (i : ℕ) (hi : i < u.val) : ¬ liveAt A W s i := by
    intro prev
    apply arr (by omega)
    exact persist A W s i (u.val-1) (by omega) (by omega) prev (by
      rw [show u.val-1+1 = u.val by omega]
      exact start)
  exact actual_diff (liveAt A W s) (fun i => A.dir (s+i) = W.dir (s+i)) u.val
    (by omega) start before (fun i le hi => persist A W s u.val i le hi start)
    (live_step A W s) (ticketDigits z r) (ticketDigits z x)
    (relative (dirs k z r) (dirs k z x)) (relative_bit _ _)

end Rank

namespace Rank
open Contacts Paths Batch SweepMatrix
open _root_.Alias29.Digest (Ticket)

theorem read_family {q n : ℕ} (k : Fin 3) (z : Fin 11) (r : Ticket) (a : Bucket q)
    (g : Fin n → Fin q) (inj : Function.Injective g) (S : Finset (Fin q))
    (eq : univ.image g = S) (u : Fin n → Fin 5)
    (start : ∀ i, g i ∈ SweepMatrix.active k a r z (u i).val)
    (arr : ∀ i, 0 < (u i).val → g i ∉ SweepMatrix.active k a r z ((u i).val-1)) :
    let y := readRuns (fun i => readDraw (digitsAt z) (ticketDigits z r) (dirs k z r) (u i))
      (fun i => drawOf k z (a (g i)))
    (∀ d, d ∈ y.miss ↔ ∀ l ∈ S, d ∈ missedBy k z r (a l)) ∧
      y.count = (S ∩ SweepMatrix.active k a r z 4).card := by
  have part (i : Fin n) := ticket_read k z r (a (g i)) (u i) (mem_filter.mp (start i)).2
    (fun h e => arr i h (mem_filter.mpr ⟨mem_univ _,e⟩))
  refine tally_labels _ _ g inj S (SweepMatrix.active k a r z 4) eq (fun l => missedBy k z r (a l))
    (fun i => (part i).1) ?_
  intro i
  exact (part i).2.trans ⟨fun e => mem_filter.mpr ⟨mem_univ _,e⟩,fun h => (mem_filter.mp h).2⟩

end Rank

#print axioms Rank.tally_labels
#print axioms Rank.ticket_read
#print axioms Rank.read_family
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
