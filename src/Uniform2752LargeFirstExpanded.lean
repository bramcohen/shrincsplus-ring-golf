import Uniform2752LargeFirstRequests
import Uniform2752LargeFirstFootprint
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Refresh
open Contacts Paths Batch MiddleBand Ordering
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def counts (k : Fin 3) (a : Bucket q) (r : Ticket) (t : Timeline) :=
  ∀ z : Fin 11, (t.state z.castSucc).1.val = (active k a r z 0).card ∧
    (t.state z.succ).1.val = (active k a r z 4).card ∧
    (t.arrivals z).val = (freshSet (active k a r z)).card

theorem original_counts (k : Fin 3) (a : Bucket q) (r : Ticket) (j : ℕ)
    (h : allowed (MiddleBand.physical k q) a r) :
    counts k a r (tapeRecord k a r j) := by
  have cnt (x : Fin 12) : ((tapeRecord k a r j).state x).1.val = boundaryCount k a r x :=
    Nat.mod_eq_of_lt (boundary_limit k a r h x)
  intro z
  have bound : arrivals11 (MiddleBand.physical k q) a r z < 15 :=
    lt_of_not_ge fun bad => h (.inr (.inr (.inr ⟨z,bad⟩)))
  have arr : ((tapeRecord k a r j).arrivals z).val =
      arrivals11 (MiddleBand.physical k q) a r z := Nat.mod_eq_of_lt bound
  rw [cnt,cnt,arr,boundary_start,boundary_end,incoming_eq,following_eq,arrivals11_eq]
  exact ⟨rfl,rfl,rfl⟩

theorem rerank_counts (k : Fin 3) (a : Bucket q) (r : Ticket) (t : Timeline)
    (v : Pool (Option (Fin q)) Ranks)
    (h : counts k (helpers k a v) (rerank k r (v none)) t) :
    counts k a r t := by
  intro z
  have e := h z
  have same (i : ℕ) (hi : i ≤ 4) :
      active k (helpers k a v) (rerank k r (v none)) z i = active k a r z i :=
    active_rerank k a r z v i hi
  have hs : freshSet (active k (helpers k a v) (rerank k r (v none)) z) =
      freshSet (active k a r z) := by
    unfold freshSet
    apply biUnion_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [same (i+1) (by omega),same i (by omega)]
  rw [same 0 (by decide),same 4 le_rfl,hs] at e
  exact e

end Refresh

namespace Refresh
open Contacts Paths Batch Contacts.Sieve.Large Contacts.Sieve.Small
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem selected0 (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (a : Bucket q) (r : Ticket) :
    0 ≤ selected P k j b a r := by
  apply sum_nonneg
  intro xs _
  unfold routePrice
  apply choices_nonneg
  intro ys
  unfold markerPrice assignments
  split
  · exact sum_nonneg fun _ _ => by split <;> norm_num
  · exact le_rfl

def relaxed (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (a : Bucket q) (r : Ticket) (M : Fin 11 → Miss) : ℚ :=
  if counts k a r t ∧ tests k j t a r M then selected P k j b a r else 0

theorem fee_upper (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool) (t : Timeline)
    (a : Bucket q) (r : Ticket) (v : Pool (Option (Fin q)) Ranks) :
    Start.fee P k e j b t (helpers k a v) (rerank k r (v none)) ≤
      relaxed P k j b t a r (projected k a r (select (label (participants k a r)) v)) := by
  unfold Start.fee relaxed
  split
  · next h =>
    have ok : MiddleBand.allowed (MiddleBand.physical k q) (helpers k a v)
        (rerank k r (v none)) := h.1.2.1
    have hcnt := original_counts k _ _ j ok
    rw [h.2] at hcnt
    rw [if_pos ⟨rerank_counts k a r t v hcnt,rerank_tests k a r j t v h.1.1 h.2⟩,
      selected_fixed]
  · split
    · exact selected0 ..
    · exact le_rfl

end Refresh
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Refresh
open Start

theorem avg_select {B L : Type} [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]
    {X : B → Type} [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)] (S : B → Finset L)
    (F : Slice (Group S) X → ℚ) :
    avg (fun v => F (select (label S) v)) = avg F := by
  unfold avg
  rw [div_eq_div_iff (by positivity) (by positivity),mul_comm _ (Fintype.card (Pool (Option L) X) : ℚ)]
  exact uniform (label S) (distinct S) F

theorem avg_order {X : Type} [Fintype X] {F G : X → ℚ} (h : ∀ x, F x ≤ G x) :
    avg F ≤ avg G :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

theorem fiber_order {X A B : Type} [Fintype X] [Fintype A] [Fintype B]
    (e : X ≃ A × B) (t : X → A) {q : ℕ} (S : Finset (Fin q))
    {F G : X → (Fin q → X) → ℚ} (h : ∀ r a, F r a ≤ G r a) :
    avg (fun r => fiber e (t r) S (F r)) ≤ avg (fun r => fiber e (t r) S (G r)) := by
  exact avg_order fun r => sum_le_sum fun _ _ => avg_order fun _ => h r _

end Refresh

namespace Refresh
open Start Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def integrated (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (a : Bucket q) :=
  avg fun w => relaxed P k j b t a r (projected k a r w)

theorem integrate (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (a : Bucket q) :
    avg (fun v : Pool (Option (Fin q)) Ranks =>
      fee P k e j b t (helpers k a v) (rerank k r (v none))) ≤
        integrated P k j b t r a := by
  letI : ∀ z, Nonempty (Ranks z) := fun z => ⟨⟨0,(Paths.limits z.val).1⟩⟩
  refine le_trans ?_ (le_of_eq (avg_select (participants k a r)
    (fun w => relaxed P k j b t a r (projected k a r w))))
  exact avg_order (fee_upper P k e j b t a r)

theorem fiber_bound (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) :
    avg (fun r => fiber (unpackTicket k) (Event.owner k r) S (fun a => fee P k e j b t a r)) ≤
      avg (fun r => fiber (unpackTicket k) (Event.owner k r) S (integrated P k j b t r)) := by
  rw [fiber_ranks k S (fun r a => fee P k e j b t a r)]
  exact fiber_order (unpackTicket k) (Event.owner k) S
    (F := fun r a => avg fun v : Pool (Option (Fin q)) Ranks =>
      fee P k e j b t (helpers k a v) (rerank k r (v none)))
    (G := integrated P k j b t) (integrate P k e j b t)

end Refresh
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Donor Contacts.Sieve
open Uniform2752InteriorBandTariff
variable {q : ℕ}

def termList (K : Consts) (q z u d s : ℕ) :=
  polynomial K q ((Wave.coverage q z u d).getD s 0)

def ordinaryDates (j : ℕ) (M : Fin 11 → Miss) :=
  (range 44).filter fun s => s ≠ j ∧ ∃ z : Fin 11, ∃ i ∈ M z, s = 4*z.val+i.val

theorem plan_cover {p : Tapes (Fin q)} {w : Path} {j z u d : ℕ}
    (M : Fin 11 → Miss)
    (need : ∀ b : Fin 11, ∀ i ∈ M b, request p w j (4*b.val+i.val))
    (center : ∀ b : Fin 11, ∀ i ∈ M b, ∀ l,
      p.pos l (4*b.val+i.val) = w.site (4*b.val+i.val) →
      p.dir l (4*b.val+i.val) = w.dir (4*b.val+i.val))
    (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
    (K : Consts) (hu : 0 < K.weight)
    (check : ∀ s, s < 36 → j < s →
      Later.Words.complete K q ((Wave.coverage q z u d).getD s 0) = true) :
    let S := ordinaryDates j M
    let T := termList K q z u d
    1 ≤ ∑ a ∈ (plans w S j T).filter (fun a => ∀ v ∈ footprint w S a, occupied p v.1 v.2),
      pickCost S K T a := by
  intro S T
  apply simultaneous
  intro s hs
  obtain ⟨live,diff,b,i,mem,eq⟩ := mem_filter.mp hs
  subst s
  have req := need b i mem
  have same := center b i mem
  apply paid_cover (mem_range.mp live) diff req same
  intro early after nd no
  exact ordinary_cover early after req same nd no vz book K hu (check _ early after)

end Refresh

namespace Refresh
open Contacts Paths Batch Ordering
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def summaryTests (k : Fin 3) (j : ℕ) (t : Timeline) (a : Bucket q) (r : Ticket)
    (M : Fin 11 → Miss) :=
  counts k a r t ∧ Guard (Event.terminal k ∘ a) (Event.terminal k r) ∧
    ∀ z : Fin 11, Slots.pass j z (M z) (t.state z.castSucc) (t.state z.succ)

def expanded (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (a : Bucket q) (r : Ticket) (M : Fin 11 → Miss) (K : Consts) (T : ℕ → Terms) : ℚ :=
  if summaryTests k j t a r M then
    let S := ordinaryDates j M
    let w := Event.path k r
    ∑ m ∈ (plans w S j T).filter (fun m => ∀ v ∈ footprint w S m,
        occupied (Event.tapes k a) v.1 v.2),
      pickCost S K T m * selected P k j b a r
  else 0

theorem expanded_nonneg (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (a : Bucket q) (r : Ticket) (M : Fin 11 → Miss) (K : Consts) (T : ℕ → Terms) :
    0 ≤ expanded P k j b t a r M K T := by
  unfold expanded
  split
  · exact sum_nonneg fun m _ => mul_nonneg
      (prod_nonneg fun _ _ => pricePick_nonneg K _ _) (selected0 P k j b a r)
  exact le_rfl

theorem expanded_bound (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (a : Bucket q) (r : Ticket) (v : Slice (Group (participants k a r)) Ranks)
    {z u d : ℕ} (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
    (K : Consts) (hu : 0 < K.weight)
    (check : ∀ s, s < 36 → j < s →
      Sieve.Later.Words.complete K q ((Wave.coverage q z u d).getD s 0) = true) :
    relaxed P k j b t a r (projected k a r v) ≤
      expanded P k j b t a r (projected k a r v) K (termList K q z u d) := by
  unfold relaxed
  split
  · next h =>
      have keep : summaryTests k j t a r (projected k a r v) :=
        ⟨h.1,h.2.1,fun l => (h.2.2 l).1⟩
      have cover := plan_cover (p := Event.tapes k a) (w := Event.path k r)
        (j := j) (projected k a r v) (fun l => (h.2.2 l).2)
        (projected_follow k a r v) vz book K hu check
      rw [expanded,if_pos keep]
      dsimp only
      rw [← sum_mul]
      exact le_mul_of_one_le_left (selected0 P k j b a r) cover
  exact expanded_nonneg P k j b t a r _ K _

end Refresh

namespace Refresh
open Start Contacts Paths Batch
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def scheduledSum (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (K : Consts) (T : ℕ → Terms) (r : Ticket) (a : Bucket q) :=
  avg fun v => expanded P k j b t a r (projected k a r v) K T

theorem expanded_fiber (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) {z u d : ℕ} (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
    (K : Consts) (hu : 0 < K.weight)
    (check : ∀ s, s < 36 → j < s →
      Sieve.Later.Words.complete K q ((Wave.coverage q z u d).getD s 0) = true) :
    avg (fun r => fiber (unpackTicket k) (Event.owner k r) S (fun a => fee P k e j b t a r)) ≤
      avg (fun r => fiber (unpackTicket k) (Event.owner k r) S
        (scheduledSum P k j b t K (termList K q z u d) r)) := by
  refine (fiber_bound P k e j b t S).trans ?_
  refine fiber_order (unpackTicket k) (Event.owner k) S
    (F := integrated P k j b t)
    (G := scheduledSum P k j b t K (termList K q z u d)) ?_
  intro r a
  unfold integrated scheduledSum
  exact avg_order fun v => expanded_bound P k j b t a r v vz book K hu check

end Refresh
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
