import Uniform2754TransportBottom
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom
open Uniform2754.Calls
noncomputable section
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 550
set_option autoImplicit false

/-! The four index blocks of a lower packet (R1Release, checklist 2.2.5): the position in
bits 8 to 55, `degree + 1` in bits 72 to 77, the site in bits 78 to 89 and the row in bits 90
to 95, with the operands from bit 254. Each is recovered by division and remainder, so equal
packets have equal indices. -/

theorem position_field (p j i d x y) : ((packet p j i d x y).val / 2^8) % 2^48 = p.val := by
  have hr := j.property
  simp only [packet,serial]
  omega

theorem degree_field (p j i d x y) : ((packet p j i d x y).val / 2^72) % 64 = d.val + 1 := by
  have hr := j.property
  simp only [packet,serial]
  omega

theorem site_field (p j i d x y) : ((packet p j i d x y).val / 2^78) % 4096 = i.val := by
  have hr := j.property
  simp only [packet,serial]
  omega

/-- Equal packets have equal position, row, site and degree: the four blocks are pairwise
disjoint and determine the index. -/
theorem packet_indices_eq {p p' j j' i i' d d' x x' y y'}
    (h : packet p j i d x y = packet p' j' i' d' x' y') :
    p = p' ∧ j = j' ∧ i = i' ∧ d = d' := by
  have hv : (packet p j i d x y).val = (packet p' j' i' d' x' y').val := congrArg (fun c => c.val) h
  have h1 := position_field p j i d x y
  have h2 := position_field p' j' i' d' x' y'
  have h3 := row_field p j i d x y
  have h4 := row_field p' j' i' d' x' y'
  have h5 := site_field p j i d x y
  have h6 := site_field p' j' i' d' x' y'
  have h7 := degree_field p j i d x y
  have h8 := degree_field p' j' i' d' x' y'
  rw [hv] at h1 h3 h5 h7
  refine ⟨Fin.ext ?_, Subtype.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
  · omega
  · omega
  · omega
  · omega

end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom
