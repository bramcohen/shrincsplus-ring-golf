import HeavyMoveCounts2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


variable {r : Row} {s : State}

theorem Counts.expand_ok (h : Counts r s) (t : ℕ) (d : Transition) (hd : d ∈ expand r t s) :
    Counts r (target r t (s.reset r t) d.1 d.2) := by
  let u := s.reset r t
  have hu : Counts r u := h.reset t
  unfold expand at hd
  obtain ⟨split,hs,hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨a,ha,hd⟩ := List.mem_flatMap.mp hd
  have cap : split.active.length ≤ u.marks.active.length := split_length hs
  have size : a < u.center - u.marks.active.length + 1 := List.mem_range.mp ha
  have active := hu.active
  have le : a + split.active.length ≤ u.center := by omega
  try dsimp only at hd
  split at hd
  · simp at hd
  rename_i gate
  have last : t = r.last → a + split.active.length = u.center := by
    intro eq
    by_contra no
    apply gate
    change ((t == r.last) && (a + split.active.length != u.center)) = true
    simp [eq,no]
  obtain ⟨mode,hm,hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
  have ok := fits_moves hu le last _ mode (List.mem_range.mp hm) hv
  exact ok.target _ (Nat.le_add_left _ _) t

theorem Counts.edges_ok (h : Counts r s) (t w : ℕ) (v : State × ℕ)
    (hv : v ∈ edges rankPrice r t (s,w)) : Counts r v.1 := by
  rw [edges_expand] at hv
  obtain ⟨d,hd,hv⟩ := List.mem_flatMap.mp hv
  unfold applyTransition emit at hv
  split at hv
  · simp at hv
  obtain rfl := List.mem_singleton.mp hv
  exact h.expand_ok t d hd

def AllCounts (r : Row) (l : Layer) := ∀ v ∈ l, Counts r v.1

theorem combine_ok {l : Layer} (h : AllCounts r l) (v : State × ℕ) (hv : Counts r v.1) :
    AllCounts r (combine l v) := by
  cases l with
  | nil => simpa [AllCounts,combine] using hv
  | cons u l =>
    have hu := h u (by simp)
    have hl : AllCounts r l := fun w hw => h w (List.mem_cons_of_mem _ hw)
    rw [combine]
    split
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact hu
      · exact hl w hw
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact hv
      · exact h w hw

theorem collect_ok {l : Layer} (h : AllCounts r l) : AllCounts r (collect l) := by
  have fold (xs acc : Layer) (a : AllCounts r acc) (b : AllCounts r xs) :
      AllCounts r (xs.foldl combine acc) := by
    induction xs generalizing acc with
    | nil => exact a
    | cons x xs ih =>
      exact ih _ (combine_ok a x (b x (by simp))) (fun v hv => b v (List.mem_cons_of_mem _ hv))
  exact fold _ _ (by simp [AllCounts]) (fun v hv => h v ((List.mergeSort_perm _ _).mem_iff.mp hv))

theorem reduced_ok (r : Row) (cut t : ℕ) : AllCounts r (reduced r cut t) := by
  induction t with
  | zero =>
    intro v hv
    rw [reduced,initial] at hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact ⟨by simp [State.busy],Nat.le_of_lt_succ (List.mem_range.mp hi),Nat.zero_le _⟩
  | succ t ih =>
    rw [reduced]
    apply collect_ok
    intro v hv
    obtain ⟨u,hu,hv⟩ := List.mem_flatMap.mp hv
    exact (ih u (List.mem_filter.mp hu).1).edges_ok t u.2 v hv

#print axioms Counts.expand_ok
#print axioms Counts.edges_ok
#print axioms combine_ok
#print axioms collect_ok
#print axioms reduced_ok
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
