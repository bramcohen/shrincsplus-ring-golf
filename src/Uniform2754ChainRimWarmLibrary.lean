import Uniform2754ChainRimWarmQuote
import Uniform2754ChainRimWarmIdle
import Uniform2754ChainRimOffsetLibrary
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial ChainRim.PackedRow


def joint (W : Library) (q : ℕ) (d : Fin 4) : Cohorts.Offset.WordPrice :=
  fun seven m k a t h c7 z7 tag v c n u r c8 z8 =>
    menuCost W q d (seven.base.lit+a) m v (Adjusted.terminal q d seven (seven.step k a t h tag) a n c u r c7 z7 c8 z8)


theorem jointCell (W : Library) (ready : W.Ready) {n : ℕ} (lo : 3 ≤ n) (hi : n ≤ 28)
    (d : Fin 4) {m : Mask} (hm : m ∈ Bands.first d) (v : Mask) (s t : Marked)
    (p y c u r c7 z7 c8 z8 : ℕ) (total : s.base.lit+p ≤ n) (last : t.base.lit+y ≤ n) :
    let x := Adjusted.terminal n d s t p y c u r c7 z7 c8 z8
    Temperature.bill x n d m v (program n d) ≤ menuCost W n d (s.base.lit+p) m v x := by
  intro x
  have lim : x.ctx.common+x.ctx.extra ≤ n := by
    change n-(s.base.lit+p+y)+(s.base.lit+p-t.base.lit) ≤ n
    omega
  have cap : x.limit ≤ n := by
    change (if t.base.lit+y ≤ 5 then t.base.lit+y else min n (blockLimit (t.base.lit+y))) ≤ n
    split <;> omega
  have hc : ∀ b ∈ x.ctx.blocks,0 ≤ b.u := by
    intro b hb
    simp only [x,Adjusted.terminal,five,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl <;> norm_num
  refine Temperature.billUpper x n d m v (program n d) lim hc (W.P n d (s.base.lit+p) m)
    (W.T n d x.limit v) ?_ ?_
  · exact ready.front n lo hi d (s.base.lit+p) total m hm
  intro b a ha j hj
  have same : latePart x.ctx b n a j = latePart (shell n) b n a j := by
    funext V
    cases V <;> rfl
  rw [same]
  exact ready.rear n lo hi d x.limit cap v b a (by omega) j hj

set_option maxHeartbeats 700000 in
theorem jointValid [Fact _root_.Uniform2754.WarmReplay] (now : Current) (W : Library) (ready : W.Ready) :
    ∀ j : Band,j.val < 3 → ∀ i n,3 ≤ n → n ≤ 28 → ∀ d,
    Cohorts.Offset.GuideCheck ChainRim.guide i n d j (joint W n d) := by
  intro j hj i n lo hi d a g well m hm r hr tr act z hz endA pay tagOk
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  obtain ⟨P,hP⟩ := Adjusted.toTerminal (d:=d) well hr hz pay
  rw [Fintype.card_fin] at hP
  refine Temperature.tariffsFromRun (Temperature.activated now well hr) P hu well.ready (by simpa using hi) (w:=2)
    (fun _ hx => directSlot well hr hz hx hu) ?_
  change Temperature.Check n d m (program n d) (fun v =>
     Bands.Cohorts.Offset.profile z (Cohorts.moved 7 g r)
       (Bands.Cohorts.Offset.lookup g r m (joint W n d) v)) (PackedRow.physical P n 2)
  rw [hP]
  have total : (detail 7 g).base.lit + Bands.activations g r ≤ n := by
    change (Cohorts.live g).card + Bands.activations g r ≤ n
    rw [←onCard hr]
    simpa using card_le_univ (univ.filter fun j => r j ≠ .dark)
  let eight := detail 8 (Cohorts.moved 7 g r)
  have last : eight.base.lit + Bands.activations (Cohorts.moved 7 g r) z ≤ n := by
    change (Cohorts.live (Cohorts.moved 7 g r)).card + Bands.activations (Cohorts.moved 7 g r) z ≤ n
    have z8 := onCard hz
    rw [show (Cohorts.live (Cohorts.moved 7 g r)).card + Bands.activations (Cohorts.moved 7 g r) z = _ from z8.symm]
    simpa using card_le_univ (univ.filter fun j => z j ≠ .dark)
  intro v
  have bound := jointCell W ready lo hi d hm v (detail 7 g) eight (Bands.activations g r)
    (Bands.activations (Cohorts.moved 7 g r) z)
    (Cohorts.live (Cohorts.moved 8 (Cohorts.moved 7 g r) z)).card
    (Cohorts.late 8 (Cohorts.moved 7 g r) z) (Cohorts.hits 8 (Cohorts.moved 7 g r) z)
    (Cohorts.Offset.used 7 g r) (Cohorts.Offset.spent 7 g r)
    (Cohorts.Offset.used 8 (Cohorts.moved 7 g r) z)
    (Cohorts.Offset.spent 8 (Cohorts.moved 7 g r) z)
    total last
  unfold eight at bound
  rw [nextMarks well hr 7 rfl m tr.ne'] at bound
  rw [nextMarks well hr 7 rfl m tr.ne']
  exact bound.trans (le_max_right ..)

#print axioms jointValid
