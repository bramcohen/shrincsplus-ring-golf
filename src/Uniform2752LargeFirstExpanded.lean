import Uniform2752LargeFirstFootprint
import Uniform2752LargeFirstIntegrated

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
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
    avg (fun r => Start.fiber (unpackTicket k) (Event.owner k r) S (fun a => fee P k e j b t a r)) ≤
      avg (fun r => Start.fiber (unpackTicket k) (Event.owner k r) S
        (scheduledSum P k j b t K (termList K q z u d) r)) := by
  refine (fiber_bound P k e j b t S).trans ?_
  refine fiber_order (unpackTicket k) (Event.owner k) S
    (F := integrated P k j b t)
    (G := scheduledSum P k j b t K (termList K q z u d)) ?_
  intro r a
  unfold integrated scheduledSum
  exact avg_order fun v => expanded_bound P k j b t a r v vz book K hu check

end Refresh

#print axioms Refresh.plan_cover
#print axioms Refresh.expanded_bound
#print axioms Refresh.expanded_fiber
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
