import HeavySlots2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

section
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


variable {r : Row} {s : State} {i t : ℕ} {v : Move}

theorem fits_idle (h : Counts r s) (last : t = r.last → i = s.center)
    (serves : Bool) (next w : ℕ) (lower : i ≤ next) (upper : next ≤ s.busy)
    (mem : v ∈ (if t == r.last || serves || s.center != 0 then
      [Move.mk next false 0 s.pending
        (if t == r.last || (!serves && i == s.center) then .old else .skip)
        w (s.center+2) false] else [])) : FitsMove r s i v := by
  split at mem
  · obtain rfl := List.mem_singleton.mp mem
    have hb := h.busy
    have hn := h.count
    split
    · next test =>
        have e : i = s.center := by
          simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at test
          exact test.elim last And.right
        constructor <;> simp <;> omega
    · constructor <;> simp <;> omega
  · simp at mem

theorem fits_moves (h : Counts r s) (le : i ≤ s.center) (last : t = r.last → i = s.center)
    (base mode : ℕ) (hm : mode < if s.pending then 3 else 1)
    (mem : v ∈ moves r t s i base mode) : FitsMove r s i v := by
  have upper : i + (mode == 2).toNat ≤ s.busy := by
    cases hp : s.pending
    · have m0 : mode = 0 := by simp [hp] at hm; omega
      simpa [State.busy,hp,m0] using le
    · have bound : (mode == 2).toNat ≤ 1 := by cases (mode == 2) <;> decide
      simp only [State.busy,hp,Bool.toNat_true]
      omega
  have lower := Nat.le_add_right i (mode == 2).toNat
  unfold moves at mem
  dsimp only at mem
  split at mem
  · exact fits_idle h last _ _ _ lower upper mem
  · rcases List.mem_append.mp mem with idle|act
    · exact fits_idle h last _ _ _ lower upper idle
    · obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp act
      exact fits_activate h t i _ _ a lower upper ha

theorem FitsMove.update (ok : FitsMove r s i v) (m : Marks) (hm : m.active.length ≤ i)
    (bit : ℕ) : (m.update s.center bit v.check).active.length ≤ v.center := by
  have a := ok.marks
  have b := ok.old
  cases e : v.check <;> simp [Marks.update,e] at a b ⊢
  all_goals first | omega | (split <;> simp <;> omega)

theorem FitsMove.target (ok : FitsMove r s i v) (m : Marks) (hm : m.active.length ≤ i) (t : ℕ) :
    Counts r (target r t s m v) := by
  refine ⟨ok.busy,ok.cap,?_⟩
  have h := ok.update m hm (2^(t%4))
  unfold Prefix.target
  dsimp only
  split
  · exact Nat.zero_le _
  · simpa [updated,Marks.sort] using h
end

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

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
