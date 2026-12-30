import Std

/-! SignLogHT3HeapReturn2752, stable compaction of output indices.
A cell is one pointer. A store preserves every other cell. -/
namespace Alias29.U2752.Top.HeapReturn
set_option autoImplicit false

variable {α β : Type}

def Segment (m : Nat → α) : Nat → List α → Prop
  | _, [] => True
  | i, x :: xs => m i = x ∧ Segment m (i+1) xs

def write (m : Nat → α) (k : Nat) (x : α) : Nat → α :=
  fun i => if i = k then x else m i

theorem Segment.after {m : Nat → α} {i k : Nat} {xs : List α}
    (s : Segment m i xs) (lt : k < i) (x : α) : Segment (write m k x) i xs := by
  induction xs generalizing i with
  | nil => trivial
  | cons y ys ih =>
    obtain ⟨first,next⟩ := s
    exact ⟨by rw [write,if_neg (by omega),first],ih next (by omega)⟩

theorem Segment.push {m : Nat → α} {i : Nat} {xs : List α}
    (s : Segment m i xs) (x : α) :
    Segment (write m (i + xs.length) x) i (xs ++ [x]) := by
  induction xs generalizing i with
  | nil => simp [Segment,write]
  | cons y ys ih =>
    obtain ⟨first,next⟩ := s
    rw [List.cons_append,List.length_cons,show i + (ys.length + 1) = i+1 + ys.length by omega]
    exact ⟨by rw [write,if_neg (by omega),first],ih next⟩

def compact (keep : α → Bool) : Nat → Nat → Nat → (Nat → α) → Nat × (Nat → α)
  | 0, _, k, m => (k,m)
  | n+1, i, k, m =>
    let x := m i
    if keep x then compact keep n (i+1) (k+1) (write m k x)
    else compact keep n (i+1) k m

theorem compact_from (keep : α → Bool) (xs : List α) (i : Nat) (out : List α)
    (m : Nat → α) (room : out.length ≤ i)
    (done : Segment m 0 out) (rest : Segment m i xs) :
    let result := compact keep xs.length i out.length m
    result.1 = (out ++ xs.filter keep).length ∧ Segment result.2 0 (out ++ xs.filter keep) := by
  induction xs generalizing i out m with
  | nil => simpa [compact] using done
  | cons x xs ih =>
    obtain ⟨read,tail⟩ := rest
    dsimp only
    rw [List.length_cons,compact,read,List.filter_cons]
    split
    · have prev := done.push x
      rw [Nat.zero_add] at prev
      have step := ih (i+1) (out ++ [x]) (write m out.length x)
        (by simp; omega) prev (tail.after (by omega) x)
      simpa only [List.length_append,List.length_cons,List.length_nil,List.append_assoc,
        List.singleton_append] using step
    · exact ih (i+1) out m (by omega) done tail

theorem compact_filter (keep : α → Bool) (xs : List α) (m : Nat → α)
    (start : Segment m 0 xs) :
    let result := compact keep xs.length 0 0 m
    result.1 = (xs.filter keep).length ∧ Segment result.2 0 (xs.filter keep) :=
  compact_from keep xs 0 [] m (Nat.le_refl _) trivial start

def lone [Inhabited α] [BEq β] (value : α → β) (es : List α) (i : Nat) :=
  (es.map value).count (value (es.getD i default)) == 1

theorem lone_iff_clear [Inhabited α] [BEq β] [LawfulBEq β]
    (value : α → β) (es : List α) (i : Nat) (valid : i < es.length) :
    lone value es i = true ↔
      ¬ (es.map value).count (value (es.getD i default)) > 1 := by
  have get : es.getD i default = es[i] := by
    simp [List.getD,List.getElem?_eq_getElem valid]
  have pos : 0 < (es.map value).count (value (es.getD i default)) :=
    List.count_pos_iff.mpr (List.mem_map.mpr ⟨es[i],List.getElem_mem valid,by rw [get]⟩)
  rw [lone,beq_iff_eq]
  omega

theorem compact_lone [Inhabited α] [BEq β] (value : α → β) (es : List α)
    (xs : List Nat) (m : Nat → Nat) (start : Segment m 0 xs) :
    let result := compact (lone value es) xs.length 0 0 m
    let kept := xs.filter (lone value es)
    result.1 = kept.length ∧ Segment result.2 0 kept ∧ result.1 ≤ xs.length := by
  obtain ⟨len,out⟩ := compact_filter (lone value es) xs m start
  exact ⟨len,out,by rw [len]; exact List.length_filter_le _ _⟩

end Alias29.U2752.Top.HeapReturn
