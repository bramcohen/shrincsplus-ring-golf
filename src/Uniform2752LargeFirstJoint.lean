import Uniform2752LargeFirstProduct
import Uniform2752LargeFirstOrders
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset SweepMatrix
open scoped Classical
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
    (start : ∀ i, g i ∈ active k a r z (u i).val)
    (arr : ∀ i, 0 < (u i).val → g i ∉ active k a r z ((u i).val-1)) :
    let y := readRuns (fun i => readDraw (digitsAt z) (ticketDigits z r) (dirs k z r) (u i))
      (fun i => drawOf k z (a (g i)))
    (∀ d, d ∈ y.miss ↔ ∀ l ∈ S, d ∈ missedBy k z r (a l)) ∧
      y.count = (S ∩ active k a r z 4).card := by
  have part (i : Fin n) := ticket_read k z r (a (g i)) (u i) (mem_filter.mp (start i)).2
    (fun h e => arr i h (mem_filter.mpr ⟨mem_univ _,e⟩))
  refine tally_labels _ _ g inj S (active k a r z 4) eq (fun l => missedBy k z r (a l))
    (fun i => (part i).1) ?_
  intro i
  exact (part i).2.trans ⟨fun e => mem_filter.mpr ⟨mem_univ _,e⟩,fun h => (mem_filter.mp h).2⟩

end Rank
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Ordering
variable {L : Type} [DecidableEq L] (C : ℕ → Finset L)

def carrier := C 0 ∪ freshSet C

theorem contains {i : ℕ} (hi : i ≤ 4) : C i ⊆ carrier C := by
  induction i with
  | zero => exact subset_union_left
  | succ i ih =>
    intro l hl
    by_cases h : l ∈ C i
    · exact ih (by omega) h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_sdiff.mpr ⟨hl,h⟩⟩)

theorem separate
    (run : ∀ i j, i ≤ j → j < 4 → ∀ x ∈ C i, x ∈ C (j+1) → x ∈ C j) :
    Disjoint (C 0) (freshSet C) := by
  refine disjoint_left.mpr fun l h0 hl => ?_
  obtain ⟨i,entry,prior⟩ := hasTurn hl
  exact prior (run 0 i.val (Nat.zero_le _) i.isLt l h0 entry)

def chosen : Option L → Finset L
  | none => ∅
  | some l => {l}

theorem groups (f : Option L) (hf : ∀ l, f = some l → l ∈ freshSet C) :
    additional (freshSet C) f ∪ chosen f = freshSet C ∧
      Disjoint (additional (freshSet C) f) (chosen f) := by
  cases f with
  | none => simp [additional,chosen]
  | some l =>
    rw [additional,chosen,union_comm,singleton_union,insert_erase (hf l rfl)]
    exact ⟨rfl,disjoint_singleton_right.mpr (notMem_erase _ _)⟩

theorem survivor_count
    (run : ∀ i j, i ≤ j → j < 4 → ∀ x ∈ C i, x ∈ C (j+1) → x ∈ C j)
    (f : Option L) (hf : ∀ l, f = some l → l ∈ freshSet C) :
    (C 0 ∩ C 4).card + (additional (freshSet C) f ∩ C 4).card +
      (chosen f ∩ C 4).card = (C 4).card := by
  obtain ⟨eq,dis⟩ := groups C f hf
  have h (S T : Finset L) (d : Disjoint S T) :
      (S ∩ C 4).card + (T ∩ C 4).card = ((S ∪ T) ∩ C 4).card := by
    rw [union_inter_distrib_right,card_union_of_disjoint (d.mono inter_subset_left inter_subset_left)]
  rw [Nat.add_assoc,h _ _ dis,eq,h _ _ (separate C run),← carrier,inter_eq_right.mpr (contains C le_rfl)]

end Ordering

namespace Rank
open Contacts Paths Batch Ordering
open _root_.Alias29.Digest (Ticket)

theorem mem_all {X : Type} (center same : X → Fin 4 → Prop)
    (t : Digits) (y : X → Digits) (d : Fin 4) :
    d ∈ allMiss center same t y ↔ ∀ l, d ∈ misses (center l) (same l) t (y l) := by
  exact mem_filter.trans (and_iff_right (mem_univ _))

theorem joint_mask {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket) (z : Fin 11)
    (f : Option (Fin q)) (hf : ∀ l, f = some l → l ∈ freshSet (active k a r z))
    (U V W : Miss)
    (hu : ∀ d, d ∈ U ↔ ∀ l ∈ active k a r z 0, d ∈ missedBy k z r (a l))
    (hv : ∀ d, d ∈ V ↔ ∀ l ∈ additional (freshSet (active k a r z)) f,
      d ∈ missedBy k z r (a l))
    (hw : ∀ d, d ∈ W ↔ ∀ l ∈ chosen f, d ∈ missedBy k z r (a l)) :
    (U ∩ V) ∩ W = rawMask (unpaid k a r) z := by
  rw [ticket_mask]
  ext d
  rw [mem_inter,mem_inter,hu,hv,hw,mem_all]
  change _ ↔ ∀ l, d ∈ missedBy k z r (a l)
  constructor
  · rintro ⟨⟨ini,new⟩,sel⟩ l
    by_cases h : l ∈ carrier (active k a r z)
    · unfold carrier at h
      rw [← (groups _ f hf).1] at h
      rcases mem_union.mp h with h|h
      · exact ini l h
      rcases mem_union.mp h with h|h
      · exact new l h
      · exact sel l h
    · exact mem_filter.mpr ⟨mem_univ _,fun c =>
        (h (contains _ (show d.val ≤ 4 by omega) (mem_filter.mpr ⟨mem_univ _,c⟩))).elim⟩
  · exact fun h => ⟨⟨fun l _ => h l,fun l _ => h l⟩,fun l _ => h l⟩

end Rank

namespace Rank
open Contacts Paths Batch Ordering
open _root_.Alias29.Digest (Ticket)

def chosenRun {q : ℕ} (k : Fin 3) (z : Fin 11) (r : Ticket) (a : Bucket q)
    (f : Option (Fin q)) : Outcome :=
  match f with
  | none => ⟨univ,0,1⟩
  | some l =>
    let u := turn (active k a r z) l
    let x := readDraw (digitsAt z) (ticketDigits z r) (dirs k z r) u.succ (drawOf k z (a l))
    ⟨x.miss,x.carry.toNat,1⟩

theorem chosen_summary {q : ℕ} (k : Fin 3) (z : Fin 11) (r : Ticket) (a : Bucket q)
    (f : Option (Fin q)) (hf : ∀ l, f = some l → l ∈ freshSet (active k a r z)) :
    let y := chosenRun k z r a f
    (∀ d, d ∈ y.miss ↔ ∀ l ∈ chosen f, d ∈ missedBy k z r (a l)) ∧
      y.count = (chosen f ∩ active k a r z 4).card := by
  cases f with
  | none => simp [chosenRun,chosen]
  | some l =>
    obtain ⟨en,ne⟩ := at_turn (hf l rfl)
    let u := turn (active k a r z) l
    have h := ticket_read k z r (a l) u.succ (mem_filter.mp en).2
      (fun _ e => ne (mem_filter.mpr ⟨mem_univ _,e⟩))
    have bit := h.2.trans (show _ ↔ l ∈ active k a r z 4 from
      ⟨fun e => mem_filter.mpr ⟨mem_univ _,e⟩,fun m => (mem_filter.mp m).2⟩)
    constructor
    · intro d
      simp only [chosenRun,chosen,mem_singleton,forall_eq]
      exact congrArg (fun D => d ∈ D) h.1 |>.to_iff
    · by_cases e : l ∈ active k a r z 4
      · simp only [chosenRun,chosen,← show u = turn (active k a r z) l from rfl,bit.mpr e,
          inter_eq_left.mpr (singleton_subset_iff.mpr e),card_singleton]
        rfl
      · have dis : Disjoint ({l} : Finset (Fin q)) (active k a r z 4) :=
          disjoint_singleton_left.mpr e
        simp only [chosenRun,chosen,← show u = turn (active k a r z) l from rfl,
          Bool.eq_false_iff.mpr (mt bit.mp e),disjoint_iff_inter_eq_empty.mp dis,card_empty]
        rfl

end Rank

namespace Rank
open Contacts Paths Batch Ordering MiddleBand
open _root_.Alias29.Digest (Ticket)

/-- Read all initial, ordinary arriving and compulsory labels on one
physical block. Together they recover the original unpaid mask and the
outgoing count, independently of either enumeration. -/
theorem physical_block {q c m : ℕ} (k : Fin 3) (z : Fin 11) (r : Ticket) (a : Bucket q)
    (f : Option (Fin q)) (hf : ∀ l, f = some l → l ∈ freshSet (active k a r z))
    (g : Fin c → Fin q) (ig : Function.Injective g) (eg : univ.image g = active k a r z 0)
    (v : Fin m → Fin q) (iv : Function.Injective v)
    (ev : univ.image v = additional (freshSet (active k a r z)) f) :
    let C := active k a r z
    let rd := readDraw (digitsAt z) (ticketDigits z r) (dirs k z r)
    let u := readRuns (fun _ => rd 0) (fun i => drawOf k z (a (g i)))
    let d := readRuns (fun i => rd (turn C (v i)).succ) (fun i => drawOf k z (a (v i)))
    let w := chosenRun k z r a f
    (u.miss ∩ d.miss) ∩ w.miss = rawMask (unpaid k a r) z ∧
      u.count+d.count+w.count = (C 4).card := by
  let C := active k a r z
  have gin (i : Fin c) : g i ∈ C 0 := by
    unfold C
    rw [← eg]
    exact mem_image_of_mem g (mem_univ i)
  have vin (i : Fin m) : v i ∈ freshSet C := by
    rw [← (groups C f hf).1,← ev]
    exact mem_union_left _ (mem_image_of_mem v (mem_univ i))
  obtain ⟨gu,gc⟩ := read_family k z r a g ig (C 0) eg (fun _ => 0) gin
    (fun _ h => False.elim (Nat.lt_irrefl 0 h))
  obtain ⟨vu,vc⟩ := read_family k z r a v iv (additional (freshSet C) f) ev
    (fun i => (turn C (v i)).succ) (fun i => (at_turn (vin i)).1)
    (fun i _ => (at_turn (vin i)).2)
  obtain ⟨wu,wc⟩ := chosen_summary k z r a f hf
  refine ⟨joint_mask k a r z f hf _ _ _ gu vu wu,?_⟩
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) gc vc) wc).trans
    (survivor_count C (central_run (fun l => Event.path k (a l)) (Event.path k r) (4*z.val)) f hf)

end Rank
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
