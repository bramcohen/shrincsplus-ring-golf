import Uniform2754OrdinaryHistoryProbeDP
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

def branches (i : ℕ) :=
  univ.image fun x : Bits (45-i) => Probe.later i (List.ofFn x)

theorem onBranches (i : ℕ) (ys : List Bool) (e : ys.length=45-i) :
    Probe.later i ys ∈ branches i := by
  unfold branches
  rw [←e]
  exact mem_image.mpr ⟨ys.get,mem_univ _,by simp⟩

def probes (j : ℕ) (b : Bool) :=
  ((range j).biUnion fun i => univ.image (Probe.early i)) ∪
  ((Ico j 44).biUnion branches) ∪ univ.image Probe.last ∪
  (if b then {Probe.early j false} else ∅)

theorem allProbes (j : ℕ) (b : Bool) (q : Probe) : q ∈ probes j b ↔ selected j b q := by
  unfold probes selected
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · left
      rcases mem_union.mp h with h|h
      · rcases mem_union.mp h with h|h
        · obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
          obtain ⟨_,_,rfl⟩ := mem_image.mp h
          exact mem_range.mp hi
        obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
        obtain ⟨_,_,rfl⟩ := mem_image.mp h
        exact ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2,List.length_ofFn⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact trivial
    split at h
    · exact Or.inr ⟨by assumption,mem_singleton.mp h⟩
    simp at h
  rintro (h|⟨rfl,rfl⟩)
  · apply mem_union_left
    cases q with
    | early i u =>
      exact mem_union_left _ (mem_union_left _
        (mem_biUnion.mpr ⟨i,mem_range.mpr h,mem_image.mpr ⟨u,mem_univ u,rfl⟩⟩))
    | later i ys =>
      exact mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨i,mem_Ico.mpr ⟨h.1,h.2.1⟩,onBranches i ys h.2.2⟩))
    | last i => exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ i,rfl⟩)
    | cover => exact False.elim h
  simp

def completeScreen (j : ℕ) : Screen j := ⟨probes j, fun b q h => (allProbes j b q).mp h⟩

#print axioms allProbes

variable (k : Fin 3) (j : ℕ) (r : Ticket)
theorem fullProjection (hj : j<44) (n : ℕ) (x : Claims) :
    billFrom k j r x n = probeProjected k j r (probes j) n x := by
  induction n generalizing x with
  | zero =>
    rw [billFrom,atZero,splitLoss _ _ hj]
    apply sum_congr rfl
    intro b _
    have e : ((probes j b).filter fun q => ¬x q) = ∅ ↔ ∀ q,selected j b q → x q := by
      constructor
      · intro f q h
        by_contra no
        have a : q ∈ ((probes j b).filter fun q => ¬x q) := mem_filter.mpr
          ⟨(allProbes j b q).mpr h,no⟩
        simp [f] at a
      intro f
      apply eq_empty_of_forall_notMem
      intro q h
      exact (mem_filter.mp h).2 (f q ((allProbes _ _ _).mp (mem_filter.mp h).1))
    rw [unpaid,probeSweep]
    by_cases h : x (.early j b) <;> simp [Masks.ind,h,firstLoss,e]
  | succ n ih =>
    rw [billStep]
    simp_rw [ih]
    unfold probeProjected
    rw [avgSeries]
    exact sum_congr rfl fun b _ => (advance _ _ _ _ _ _ _).symm

#print axioms fullProjection
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
