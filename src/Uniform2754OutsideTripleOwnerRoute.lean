import Uniform2754OutsideTripleInteriorWeighted
import Uniform2754OutsideTripleOwnerSchedule
import Uniform2754OutsideTripleOwnerWide
import Uniform2754OutsideTripleOverlapBridgeLocal
import Uniform2754OutsideTripleOverlapVisit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Schedule
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
variable {n t b : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ}
variable (S : Schedule n)

/-- The weight can inspect rank data, terminal sites and the indicated visits.
A nonzero weight must actually realize those visits. -/
structure Supported (k : Fin 3) (r : Ticket) (W : Bucket n → ℚ) : Prop where
  nn : ∀ a, 0 ≤ W a
  seen : ∀ a, W a ≠ 0 → ∀ i, ∀ j ∈ S.times i, Used (Event.tapes k a) (Event.path k r) j i
  stable : ∀ a i x y, (draw k x).2 = (draw k y).2 →
    (Event.path k x).site 44 = (Event.path k y).site 44 →
    (∀ j ∈ S.times i, Bridge.Visit k j x y) → W (update a i x) = W (update a i y)

theorem routeLocal {L : List (Mark n)}
    (ok : ∀ m ∈ L, m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ t < m.u)
    (supported : S.Supported k r W) (hb : b≤1) (ht : t≤26)
    (i : Fin n) (away : t+1 ∉ S.times i) :
    Repair.Local k t r (fun a => W a * cost k r L a) i (0,b) (S.fee t b i) := by
  let F := fun a => W a * cost k r L a
  have nn (a) : 0 ≤ F a := mul_nonneg (supported.nn a) (indNN _)
  by_cases hit : ∃ a, F a ≠ 0 ∧ At k t r (0,b) (a i)
  · obtain ⟨a,h,at0⟩ := hit
    obtain ⟨w,g⟩ := mul_ne_zero_iff.mp h
    have live := S.window hb away (supported.seen a w i) at0
    have z : holds k r L a := by
      by_contra no
      simp [cost,Masks.ind,no] at g
    have sep (m) (hm : m ∈ L) (e : m.i = i) : t+8+b < m.u+m.c := by
      obtain ⟨y,_,after⟩ := ok m hm
      have p := z m hm
      rw [e] at p
      exact lt_of_not_ge fun bad => pairWide after bad hb y at0 p
    have same (d : Bucket n) (x y : Ticket) (fix : Owner.fixed k (t+10+b) x y)
        (visit : ∀ j ∈ S.times i, Bridge.Visit k j x y) :
        F (update d i x) = F (update d i y) := by
      exact congrArg₂ (· * ·) (supported.stable d i x y fix.1
        (Owner.later fix 44 (by omega) le_rfl) visit) (wideStable ok hb ht d i sep x y fix)
    obtain ⟨lo,hi⟩ := S.interval t i
    by_cases start : S.span t i ≤ t+1
    · let s := t+1-S.span t i
      have eq : t+1=s+S.span t i := by unfold s;omega
      refine Bridge.shortLocal hb lo hi eq (by omega) nn ?_
      intro d x y fix
      have e : s+(S.span t i+(9+b)) = t+10+b := by omega
      apply same
      · rw [←e]
        exact ⟨fix.1.2.1,fun l hl => fix.1.2.2 l (Or.inr hl),fix.2⟩
      intro j hj
      exact Bridge.bridgeVisit fix (by omega) j (S.limit i j hj) (by have := live j hj;omega)
    have sp : S.span t i = 11 := by
      unfold span at start ⊢
      split_ifs at start ⊢ with h1 h2
      · have := (mem_filter.mp h1).2.1;omega
      · have := (mem_filter.mp h2).2.1;omega
      rfl
    have rate : S.fee t b i = 1/(511+512*(b:ℚ)) := by
      unfold fee
      rw [sp]
      interval_cases b <;> norm_num
    rw [rate]
    refine freshLocal nn hb ht i ?_
    intro _ _ _ d x y fix
    exact same d x y fix fun j hj =>
      Bridge.ownerVisit fix j (S.limit i j hj) (by have := live j hj;omega)
  intro a
  have pos : 0 ≤ S.fee t b i := by
    obtain ⟨lo,hi⟩ := S.interval t i
    unfold fee
    generalize S.span t i = u at *
    interval_cases u <;> interval_cases b <;> norm_num
  refine le_trans (b:=0) (sum_nonpos ?_) (mul_nonneg pos (sum_nonneg fun x _ => nn _))
  intro x _
  split
  · rename_i hx
    exact (Classical.byContradiction fun nz =>
      hit ⟨update a i x,nz,by simpa only [update_self] using hx⟩ : F (update a i x) = 0).le
  exact le_rfl


theorem retained {j : ℕ} (supported : S.Supported k r W) (T : List ℕ)
    (away : ∀ t∈T, ∀ i, t+1 ∉ S.times i)
    (sorted : T.Pairwise (· > ·)) (pre : ∀ t∈T,t<j)
    (hj : j≤27) (hn : n≤28) (L : List (Mark n))
    (ok : ∀ m∈L, m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ ∀ t∈T, t < m.u) :
    mass (weightedCost k r W L) (fun a => deepAt j k n a r ∧ ∀ t∈T, repair t k n a r) ≤
      (1/512)^T.length * ∑ a, weightedCost k r W L a := by
  refine weighted hj hn W supported.nn T ?_ sorted pre L ok
  intro t ht M good
  have before := pre t ht
  refine S.feePair (fun a => mul_nonneg (supported.nn a) (indNN _)) ?_ hn
  intro b hb i
  exact S.routeLocal good supported hb (by omega) i (away t ht i)

#print axioms retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Schedule
