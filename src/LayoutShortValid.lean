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
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hmem
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpair
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hmem
  obtain ⟨⟨p1, p2, p3⟩, ⟨q1, q2⟩, r1⟩ := hpair
  simp only [DisjointBuffers] at *
  refine ⟨⟨⟨a1, by omega⟩, ⟨b1, by omega⟩, ⟨c1, by omega⟩, ⟨d1, by omega⟩⟩, ?_⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega

#print axioms layoutValid_of_shorter
end ShrincsGolf.Riscv
