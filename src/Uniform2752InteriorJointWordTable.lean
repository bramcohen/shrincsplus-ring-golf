import Uniform2752InteriorJointStride
import Uniform2752InteriorJointTrim

/-! JointWordTable2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
def groups {α : Type} (ids : Nat → List α) (prof : Nat → α → Profile) : Profiles :=
  (List.range 16).map fun i => (ids i).map (prof i)

structure WordLaw {α : Type} (K : Consts) (M : MaskIn)
    (ids : Nat → List α) (prof : Nat → α → Profile)
    (X : Nat → Nat → List Atom) (obs : Nat → Nat → Nat → α → List Atom) : Prop where
  hn : 0 < M.n
  hk : 0 < M.k
  hs : 0 < size K M
  ha : 0 < M.after
  mult : ∀ i, i < 16 → ∀ t ∈ ids i, (prof i t).2 ≤ M.n
  pair : ∀ i, i < 16 → ∀ t ∈ ids i, M.force ≠ 0 → pairSize (prof i t) M.force ≤ 16*M.n
  vol : ∀ c, c < M.k → ∀ m, m < size K M → weight (X c m) ≤ volume M c m
  part : ∀ c, c < M.k → ∀ m, m < size K M → ∀ i, i < 16 →
    ((ids i).flatMap (obs i c m)).Perm (X c m)
  prod : ∀ c, c < M.k → ∀ m, m < size K M → ∀ i, i < 16 → ∀ t ∈ ids i,
    mass (emit (2^stride K M) (obs i c m t)) 0 i =
      seed K M (prof i t) * factor K M (prof i t) 0 ^ c * arrival K M (prof i t) ^ m

theorem wordTable {α : Type} (K : Consts) (M : MaskIn)
    (ids : Nat → List α) (prof : Nat → α → Profile)
    (X : Nat → Nat → List Atom) (obs : Nat → Nat → Nat → α → List Atom)
    (ok : WordLaw K M ids prof X obs) :
    masks K (groups ids prof) M = some (ideal K M (fun c m => trim M.after (X c m))) := by
  have full (c : Nat) (hc : c < M.k) (m : Nat) (hm : m < size K M) :
      weight (X c m) < 2^stride K M :=
    Nat.lt_of_le_of_lt (ok.vol c hc m hm) (volumeFits K M c m ok.hn hc hm)
  apply maskSound
  constructor
  · intro g hg v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    have hi' := List.mem_range.mp hi
    exact seedFits K M _ ok.hn ok.hk ok.hs ok.ha (ok.mult i hi' t ht) (ok.pair i hi' t ht)
  · intro c hc m hm
    exact Nat.lt_of_le_of_lt (trimWeight M.after (X c m)) (full c hc m hm)
  · intro c hc m hm
    simp only [groups, List.map_map, tab]
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [← groupTrim (ids i) (obs i c m) (X c m) M.after _ 0 i
      (full c hc m hm) (ok.part c hc m hm i hi')]
    simp only [Function.comp_apply, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_apply, coeff, width, Nat.pow_mul, ok.prod c hc m hm i hi' t ht]

#print axioms wordTable
end Uniform2752InteriorBandCore.Exact
