import Uniform2754LatePrefixPermute

/-! A lane label occurs at most once among active and retired masks.
The inactive list stays disjoint from the current active set. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
variable {I : Type} {K S : Finset I} {μ : I → ℕ} {m : Marks}

structure Tracks (K : Finset I) (μ : I → ℕ) (m : Marks) (a r : List I) : Prop where
  left : m.active = a.map μ
  right : m.retired = r.map μ
  distinct : a.Nodup
  retired : r.Nodup
  inside : ∀ i ∈ a, i ∈ K
  outside : ∀ i ∈ r, i ∉ K
  absent : ∀ i, i ∉ a → i ∉ r → μ i = 0
  marked : ∀ i ∈ a ++ r, μ i ≠ 0

def Registry (K : Finset I) (μ : I → ℕ) (m : Marks) := ∃ a r, Tracks K μ m a r

theorem Registry.empty (K : Finset I) : Registry K (fun _ => 0) {} :=
  ⟨[],[],rfl,rfl,.nil,.nil,by simp,by simp,by simp,by simp⟩

variable {a r : List I}

theorem Tracks.nodup (h : Tracks K μ m a r) : (a ++ r).Nodup := by
  rw [List.nodup_append]
  exact ⟨h.distinct,h.retired,fun i hi j hr e => h.outside j hr (e ▸ h.inside i hi)⟩

theorem Tracks.sort (h : Tracks K μ m a r) : Registry K μ m.sort := by
  obtain ⟨x,p,e⟩ := sort_lanes μ a
  obtain ⟨y,q,g⟩ := sort_lanes μ r
  refine ⟨x,y,?_,?_,p.nodup_iff.mp h.distinct,q.nodup_iff.mp h.retired,?_,?_,?_,?_⟩
  · simp only [Marks.sort,h.left,e]
  · simp only [Marks.sort,h.right,g]
  · exact fun i hi => h.inside i (p.mem_iff.mpr hi)
  · exact fun i hi => h.outside i (q.mem_iff.mpr hi)
  · exact fun i no nr => h.absent i (fun m => no (p.mem_iff.mp m)) (fun m => nr (q.mem_iff.mp m))
  · intro i hi
    exact h.marked i ((p.append q).mem_iff.mpr hi)

variable [DecidableEq I]

def splitAt (μ : I → ℕ) (S : Finset I) (a : List I) (m : Marks) :=
  let d := partitionMarks μ (S ∩ a.toFinset) a
  {d with retired := d.retired ++ m.retired}

theorem Tracks.thin (h : Tracks K μ m a r) (sub : S ⊆ K) :
    Registry S μ (splitAt μ S a m) := by
  let T := S ∩ a.toFinset
  let yes := a.filter (· ∈ T)
  let no := a.filter (· ∉ T)
  have pos {i : I} (hi : i ∈ yes) : i ∈ S :=
    (mem_inter.mp (of_decide_eq_true (List.mem_filter.mp hi).2)).1
  have neg {i : I} (hi : i ∈ no) : i ∉ S := by
    obtain ⟨ma,e⟩ := List.mem_filter.mp hi
    exact fun ms => of_decide_eq_true e (mem_inter.mpr ⟨ms,List.mem_toFinset.mpr ma⟩)
  refine ⟨yes,no ++ r,?_,?_,h.distinct.filter _,?_,fun _ hi => pos hi,?_,?_,?_⟩
  · simp only [splitAt,partition_lanes,yes,T]
  · simp only [splitAt,partition_lanes,no,T,h.right,List.map_append]
  · rw [List.nodup_append]
    exact ⟨h.distinct.filter _,h.retired,fun i hi j hr e =>
      h.outside j hr (e ▸ h.inside i (List.mem_filter.mp hi).1)⟩
  · intro i hi
    rcases List.mem_append.mp hi with e|e
    · exact neg e
    · exact fun ms => h.outside i e (sub ms)
  · intro i hy hn
    have off := not_or.mp (mt List.mem_append.mpr hn)
    apply h.absent i _ off.2
    intro hi
    by_cases e : i ∈ T
    · exact hy (List.mem_filter.mpr ⟨hi,decide_eq_true e⟩)
    · exact off.1 (List.mem_filter.mpr ⟨hi,decide_eq_true e⟩)
  · intro i hi
    apply h.marked
    rcases List.mem_append.mp hi with e|e
    · exact List.mem_append.mpr (.inl (List.mem_filter.mp e).1)
    · rcases List.mem_append.mp e with f|f
      · exact List.mem_append.mpr (.inl (List.mem_filter.mp f).1)
      · exact List.mem_append.mpr (.inr f)

#print axioms Tracks.thin
#print axioms Tracks.sort
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
