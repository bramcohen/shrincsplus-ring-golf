import Uniform2754LateWeightedWalk
import Uniform2754LateWeightedThinning

/-! Select the correct rank transition for each local move. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

theorem all_active {l : List ℕ} {m : Marks} (h : m ∈ splitMarks l)
    (ha : m.active.length = l.length) : m = ⟨l,[]⟩ := by
  induction l generalizing m with
  | nil => simpa [splitMarks] using h
  | cons x l ih =>
    rw [splitMarks] at h
    obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp h
    have size := split_size hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · simp only [List.length_cons] at ha
      rw [ih hv (by omega)]
    · simp only [List.length_cons] at ha
      omega

def charge (b run k : ℕ) (last : Bool) (d : Check) : ℕ :=
  if last then base else
  match d with
  | .skip => base
  | .join | .leave => rate b 1 0
  | .old => if 0 < k ∧ k ≤ 3 then rate b k run else base

def streak (run k u : ℕ) (d : Check) : ℕ :=
  match d with
  | .skip | .leave => 0
  | .join => if u = 1 ∧ k < 5 then 1 else 0
  | .old => if 0 < k ∧ k ≤ 3 ∧ u = k then run+1 else 0

def Node.take (v : Node) (m : Marks) (b d k u : ℕ) (last : Bool) (a : Check) : Node :=
  ⟨(v.split m).update k (2^d) a,if last then 0 else streak v.run k u a,
    v.credit * charge b v.run k last a⟩

structure Context (v : Node) (m : Marks) (k : ℕ) : Prop where
  split : m ∈ splitMarks v.marks.active
  small : v.marks.active.length ≤ k
  full : v.run ≠ 0 → v.marks.active.length = k

variable {v : Node} {m : Marks} {k : ℕ}

theorem Context.sized (h : Context v m k) (lo : 0 < k) (hi : k ≤ 3) : k ∈ v.sizes := by
  have alt : v.run = 0 ∨ v.marks.active.length = k := or_iff_not_imp_left.mpr h.full
  simp only [Node.sizes,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
    beq_iff_eq,List.mem_cons,List.not_mem_nil]
  exact ⟨by omega,h.small,alt⟩

theorem Context.same (h : Context v m k) (all : m.active.length = v.marks.active.length) :
    v.split m = v.marks := by
  rw [all_active h.split all]
  simp [Node.split]

theorem Context.skip_old (h : Context v m k) (all : m.active.length = v.marks.active.length)
    (off : ¬ (0 < k ∧ k ≤ 3)) (d : ℕ) :
    (v.split m).update k (2^d) .old = v.marks := by
  rw [h.same all,Marks.update]
  split
  · rfl
  have a := h.small
  have e : v.marks.active = [] := List.eq_nil_of_length_eq_zero (by omega)
  have z : k = 0 := by omega
  cases eq : v.marks with
  | mk active retired =>
    rw [eq] at e
    simp at e
    simp [e,z]

theorem Context.stop (h : Context v m k) (all : m.active.length = v.marks.active.length)
    (b d u : ℕ) : v.take m b d k u true .old ∈ v.stop d := by
  by_cases ok : 0 < k ∧ k ≤ 3
  · rw [Node.stop,List.mem_cons]
    exact Or.inr (List.mem_map.mpr ⟨k,h.sized ok.1 ok.2,by simp [Node.take,h.same all,charge]⟩)
  · simp [Node.stop,Node.take,charge,h.skip_old all ok]

end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
