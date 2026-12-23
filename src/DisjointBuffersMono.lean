import ShrincsGolf.Riscv

/-! UNTESTED. Shortening either buffer at its fixed offset keeps two buffers disjoint, and an
empty buffer is disjoint from everything. -/

namespace ShrincsGolf.Riscv

theorem DisjointBuffers.shorten_left {left right : Nat × Nat} {n : Nat} (h : DisjointBuffers left right)
    (hn : n ≤ left.2) : DisjointBuffers (left.1, n) right := by
  unfold DisjointBuffers at *
  simp only at *
  omega

theorem DisjointBuffers.shorten_right {left right : Nat × Nat} {n : Nat}
    (h : DisjointBuffers left right) (hn : n ≤ right.2) : DisjointBuffers left (right.1, n) := by
  unfold DisjointBuffers at *
  simp only at *
  omega

theorem DisjointBuffers.shorten {left right : Nat × Nat} {m n : Nat}
    (h : DisjointBuffers left right) (hm : m ≤ left.2) (hn : n ≤ right.2) :
    DisjointBuffers (left.1, m) (right.1, n) :=
  (h.shorten_left hm).shorten_right hn

theorem DisjointBuffers.empty_left (offset : Nat) (right : Nat × Nat) :
    DisjointBuffers (offset, 0) right := by
  unfold DisjointBuffers
  simp

#print axioms DisjointBuffers.shorten
end ShrincsGolf.Riscv
