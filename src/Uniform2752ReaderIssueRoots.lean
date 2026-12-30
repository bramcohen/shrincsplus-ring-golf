import Uniform2752ReaderIssueLimits
import Uniform2752ReaderIssueStrip

/-! ReaderIssueBuckets2752 §§1–3. The reference list is still the
one drawn at R2. Its first offers agree with those of the indexed
root on the nonshort part. Neither padding nor a second loss is used. -/
namespace Uniform2752.Reuse.Mask.LogRows
open Uniform2752.CountScreen (data)
open Indexed
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
attribute [local irreducible] data oldChild

variable {l : ℕ} (r : Roots l)

def Roots.order := List.ofFn fun i => ((r.matchesAt i).1.val, (r.matchesAt i).2.val)

def Roots.label (side : Fin (oldChild l) ↪ Tip) (i : ℕ) : Tip :=
  if h : i < oldChild l then side ⟨i,h⟩ else 0

def Roots.packedAt (p : ℕ × ℕ) : Fin (2^256) :=
  packPair (Roots.label r.left p.1, Roots.label r.right p.2)

theorem Roots.pack_order : r.order.map r.packedAt = List.ofFn (fun i => r.encode i) := by
  rw [order,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply, packedAt, label, dif_pos (r.matchesAt i).1.isLt,
    dif_pos (r.matchesAt i).2.isLt]
  rfl

def lowTag (d : ℕ) (t : Tip) := t.val % 2^120 % d

/-- Facts from R2's nondraw selection at an enabled, nonshort row.
The order input concerns the *unindexed* list only. -/
structure Reference (d : ℕ) : Prop where
  left : ∀ k, (chain (lowTag d ∘ Roots.label r.left)
    (List.range (oldChild l)) k).length < 257
  right : ∀ k, (chain (lowTag d ∘ Roots.label r.right)
    (List.range (oldChild l)) k).length < 257
  order : r.order = ((square (oldChild l)).filter
    (agree (lowTag d ∘ Roots.label r.left) (lowTag d ∘ Roots.label r.right))).take (data l).offers

theorem safe_labels {d : ℕ} (side : Fin (oldChild l) ↪ Tip)
    (h : ∀ k, (chain (lowTag d ∘ Roots.label side) (List.range (oldChild l)) k).length < 257) :
    Safe (lowTag d) ((List.range (oldChild l)).map (Roots.label side)) := by
  constructor
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj e
    rw [Roots.label, Roots.label, dif_pos (List.mem_range.mp hi),
      dif_pos (List.mem_range.mp hj)] at e
    exact congrArg Fin.val (side.injective e)
  · intro k
    simp only [chain, List.filter_map, List.length_map]
    exact h k

theorem Reference.builds {d : ℕ} (h : Reference r d) :
    Builds (lowTag d ∘ Roots.label r.left) (List.range (oldChild l))
      (chain (lowTag d ∘ Roots.label r.left) (List.range (oldChild l))) ∧
    Builds (lowTag d ∘ Roots.label r.right) (List.range (oldChild l))
      (chain (lowTag d ∘ Roots.label r.right) (List.range (oldChild l))) :=
  ⟨build _ ⟨List.nodup_range,h.left⟩,build _ ⟨List.nodup_range,h.right⟩⟩

theorem Reference.requests {d : ℕ} (h : Reference r d) :
    ((indexed (lowTag d ∘ Roots.label r.left) (lowTag d ∘ Roots.label r.right)
      (oldChild l)).take (data l).offers).map r.packedAt = List.ofFn (fun i => r.encode i) := by
  rw [exact_order, ← h.order, Roots.pack_order]

end
end Uniform2752.Reuse.Mask.LogRows
