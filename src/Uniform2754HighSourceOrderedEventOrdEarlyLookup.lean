import Uniform2754HighSourceOrderedEventOrdEarlyPartition

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Partition
open Finset RunChain ForestMass
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem final_stop {l : List Skeleton.Span} {off j : ℕ} {a : Skeleton.Span}
    (hc : Skeleton.contiguous off l) (hj : l.length = j+1) (ha : l[j]? = some a) :
    a.stop = 2049 := by
  induction j generalizing off l with
  | zero =>
    cases l with
    | nil => simp at hj
    | cons y l =>
      simp at hj ha
      subst l
      subst y
      simpa [Skeleton.contiguous] using (Bool.and_eq_true_iff.mp hc).2
  | succ j ih =>
    cases l with
    | nil => simp at hj
    | cons y l =>
      exact ih (Bool.and_eq_true_iff.mp hc).2 (by simpa using hj) (by simpa using ha)

variable {b : ℕ → Bool} {xs : List _root_.Uniform2754.EarlyReplay.Label}
  {ls : List (List Skeleton.Span)} {r : Receipt} (h : Skeleton.partition b xs ls r)
  (i : ↥days) (j : Fin (Skeleton.width i.val.val+1))

include h in
theorem length_day : ((inputs r).day i).length = Skeleton.width i.val.val+1 := by
  have hd := day h i
  simp only [Skeleton.dayCheck,Bool.and_eq_true,beq_iff_eq] at hd
  exact hd.1.1.2.trans hd.1.1.1

def entry : Scan.Input := ((inputs r).day i)[j.val]'(by rw [length_day h i]; exact j.isLt)

theorem entries : List.ofFn (entry h i) = (inputs r).day i := by
  apply List.ext_getElem
  · rw [List.length_ofFn,length_day h i]
  intro k _ _
  simp only [List.getElem_ofFn,entry]

include h in
theorem lookup : Skeleton.boundaryCheck b xs i.val.val j.val (part ls i j) (entry h i j) ∧
    (j.val = Skeleton.width i.val.val → (part ls i j).stop = 2049) := by
  have hd := day h i
  have hc := hd
  simp only [Skeleton.dayCheck,Bool.and_eq_true,beq_iff_eq] at hd
  have ha : (spans ls i)[j.val]? = some (part ls i j) := by
    rw [← span_list h i,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt),List.getElem_ofFn]
  exact ⟨Skeleton.at_index hc ha (List.getElem?_eq_getElem _),fun he =>
    final_stop hd.1.2 (by rw [hd.1.1.1,he]) ha⟩

#print axioms lookup
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Partition
