import Uniform2754HighSourceOrderedEventOrdEarlyResidues
import Uniform2754HighSourceOrderedEventOrdEarlyAddress

/-! Every address needed to recover a route occurs in the finite
enumeration. It is enough to check the bits used in the early range. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {path : ℕ → Site} {bit b : ℕ → Bool} (hp : ∀ t, path (t+1) = step (path t) (bit t))
  (hb : ∀ i, 7 ≤ i → i ≤ 12 → bit i = b i)
local notation "Q" => fullRoots path bit
local notation "W" => window path bit

include hp hb in
theorem reach {n t : ℕ} (hl : 7 ≤ t) (hu : t+n ≤ 13) (x : Site)
    (hr : Shape.retained Q W n t x) :
    [] ∈ Skeleton.paths b n (t+1) (pos path (t+1) x).val := by
  induction n generalizing t x with
  | zero => exact False.elim hr
  | succ n ih =>
    obtain ⟨hn,hm⟩ := hr
    have he : Skeleton.root bit (t+1) = Skeleton.root b (t+1) := by
      simp [Skeleton.root,hb t hl (by omega)]
    have hx : (pos path (t+1) x).val ≠ Skeleton.root b (t+1) := by
      rw [← he,← root_val]
      exact fun h => hn ((pos_root path bit hp (by omega) (by omega) x).mpr
        (position_inj h))
    let zs (d : Bool) := Skeleton.paths b n (t+1+1)
      (Skeleton.next b (t+1) (pos path (t+1) x).val d)
    have hh (d : Bool) (h : Shape.retained Q W n (t+1) (step x d)) :
        (zs d).isEmpty = false := by
      have hn' : 0 < n := by cases n <;> simp [Shape.retained] at h ⊢
      have hit := ih (by omega) (by omega) _ h
      rw [pos_step path bit hp, next_val] at hit
      have hs : bit (t+1) = b (t+1) := hb _ (by omega) (by omega)
      simp only [Skeleton.next,hs] at hit
      have hz : [] ∈ zs d := hit
      cases eh : zs d with
      | nil => rw [eh] at hz; simp at hz
      | cons => rfl
    have htest : (Skeleton.marked b (t+1) (pos path (t+1) x).val ||
        !(zs false).isEmpty || !(zs true).isEmpty) = true := by
      rcases hm with h | h | h
      · have ht := (marked_val bit (t+1) (pos path (t+1) x)).mpr
          ((mem_window path bit _ _).mp h)
        unfold Skeleton.marked at ht ⊢
        rw [he] at ht
        rw [ht]; simp
      · simp [hh false h]
      simp [hh true h]
    unfold zs at htest
    simp only [Skeleton.paths,beq_eq_false_iff_ne.mpr hx,Bool.false_eq_true,if_false,htest,
      if_true,List.mem_cons,true_or]

theorem descend {n t x : ℕ} {p : List Bool} {d : Bool}
    (h : [] ∈ Skeleton.paths b (n+1) t x)
    (hm : p ∈ Skeleton.paths b n (t+1) (Skeleton.next b t x d)) :
    d::p ∈ Skeleton.paths b (n+1) t x := by
  rw [Skeleton.paths] at h ⊢
  split at h
  · simp at h
  rename_i he
  rw [if_neg he]
  dsimp only at h ⊢
  split
  · apply List.mem_cons_of_mem
    cases d
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨p,hm,rfl⟩)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨p,hm,rfl⟩)
  rename_i hbad
  simp [hbad] at h

include hp hb in
theorem reach_path {n t : ℕ} (hl : 7 ≤ t) (hu : t+n ≤ 13) (x : Site)
    (p : List Bool) (hr : Shape.address Q W n t x p) :
    p ∈ Skeleton.paths b n (t+1) (pos path (t+1) x).val := by
  induction p generalizing t n x with
  | nil => rw [Shape.address] at hr; exact reach hp hb hl hu x hr
  | cons d p ih =>
    cases n with
    | zero => exact False.elim hr
    | succ n =>
      rw [Shape.address] at hr
      apply descend (reach hp hb hl hu x hr.1)
      have hh := ih (by omega) (by omega) _ hr.2
      have hn : 0 < n := by
        by_contra h
        have h0 : n = 0 := by omega
        have hv := hr.2
        rw [h0] at hv
        cases p <;> simp [Shape.address,Shape.retained] at hv
      rw [pos_step path bit hp,next_val] at hh
      simp only [Skeleton.next,hb (t+1) (by omega) (by omega)] at hh ⊢
      exact hh

#print axioms reach_path
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
