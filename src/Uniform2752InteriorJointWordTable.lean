import Uniform2752InteriorJointMaskSound
import Uniform2752InteriorJointTrim

namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false

def volume (M : MaskIn) (c m : Nat) := M.n * (16*M.n)^(c+m+forced M) * 4^m

theorem volumeFits (K : Consts) (M : MaskIn) (c m : Nat)
    (hn : 0 < M.n) (hc : c < M.k) (hm : m < size K M) :
    volume M c m < 2 ^ stride K M := by
  unfold stride
  refine Nat.lt_of_le_of_lt ?_ Nat.lt_log2_self
  exact Nat.mul_le_mul (Nat.mul_le_mul_left M.n
    (Nat.pow_le_pow_right (by omega) (by omega))) (Nat.pow_le_pow_right (by decide) (by omega))

def pairSize (v : Profile) (i : Nat) :=
  let p := v.1.getD i (0,0)
  p.1 + p.2

private theorem linear (a b s : Nat) : a + (b <<< s) ≤ (a+b) * 2^s := by
  rw [Nat.shiftLeft_eq, Nat.add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right a (Nat.pow_pos (by decide))) _

theorem seedFits (K : Consts) (M : MaskIn) (v : Profile)
    (hn : 0 < M.n) (hk : 0 < M.k) (hs : 0 < size K M)
    (ha : 0 < M.after) (hv : v.2 ≤ M.n)
    (hp : M.force ≠ 0 → pairSize v M.force ≤ 16*M.n) :
    seed K M v < width K M := by
  let B := 2^stride K M
  have hb : 0 < B := Nat.pow_pos (by decide)
  have e : seed K M v ≤ volume M 0 0 * B := by
    simp only [volume, Nat.pow_zero, Nat.mul_one, Nat.zero_add, seed, forced]
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul hv
    split
    · rename_i h
      rw [Nat.pow_one]
      exact Nat.le_trans (linear _ _ _) (Nat.mul_le_mul_right B (hp h))
    · rw [Nat.pow_zero, Nat.one_mul]; exact hb
  refine Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt e
    (Nat.mul_lt_mul_of_pos_right (volumeFits K M 0 0 hn hk hs) hb)) ?_
  unfold width
  rw [Nat.pow_mul]
  change B * B ≤ B^(M.after+1)
  rw [← Nat.pow_two]
  exact Nat.pow_le_pow_right hb (by omega)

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

end Uniform2752InteriorBandCore.Exact
