import DisjointBuffersMono

/-! UNTESTED. `LayoutValid` transports to a signature length that is no larger, with the same
offsets, when the new image's `dataBase` is at least as high. -/

namespace ShrincsGolf.Riscv

theorem layoutValid_of_shorter (layout : Layout) {sizes sizes' : Sizes} {image image' : Image}
    (hs : sizes'.signature ≤ sizes.signature) (hb : dataBase image ≤ dataBase image')
    (h : LayoutValid layout sizes image) : LayoutValid layout sizes' image' := by
  obtain ⟨hmem, hpair⟩ := h
  have hl : layoutBuffers layout sizes' =
      [(layout.message, 32), (layout.secretKey, 32), (layout.publicKey, 16),
        (layout.signature, sizes'.signature)] := rfl
  have hl0 : layoutBuffers layout sizes =
      [(layout.message, 32), (layout.secretKey, 32), (layout.publicKey, 16),
        (layout.signature, sizes.signature)] := rfl
  rw [hl0] at hmem hpair
  unfold LayoutValid
  rw [hl]
  refine ⟨?_, ?_⟩
  · intro buffer hbuf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbuf
    rcases hbuf with rfl | rfl | rfl | rfl
    · have h := hmem (layout.message, 32) (by simp)
      exact ⟨h.1, by have := h.2; simp only at this ⊢; omega⟩
    · have h := hmem (layout.secretKey, 32) (by simp)
      exact ⟨h.1, by have := h.2; simp only at this ⊢; omega⟩
    · have h := hmem (layout.publicKey, 16) (by simp)
      exact ⟨h.1, by have := h.2; simp only at this ⊢; omega⟩
    · have h := hmem (layout.signature, sizes.signature) (by simp)
      exact ⟨h.1, by have := h.2; simp only at this ⊢; omega⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpair ⊢
    obtain ⟨⟨p1, p2, p3⟩, ⟨q1, q2⟩, r1⟩ := hpair
    exact ⟨⟨p1, p2, p3.shorten_right hs⟩, ⟨q1, q2.shorten_right hs⟩, r1.1.shorten_right hs, fun _ h => h.elim⟩

#print axioms layoutValid_of_shorter
end ShrincsGolf.Riscv
