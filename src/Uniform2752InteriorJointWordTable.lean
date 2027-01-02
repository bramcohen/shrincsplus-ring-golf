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

private theorem cdiv_mul_le (x d : Nat) :
    d * Uniform2752InteriorBandValue.cdiv x d ≤ x + d := by
  unfold Uniform2752InteriorBandValue.cdiv
  rw [Nat.mul_comm d]
  exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)

private theorem sumCdiv_mul_le (xs : List Nat) (L d : Nat) :
    d * (xs.map fun x => Uniform2752InteriorBandValue.cdiv (x * L) d).sum ≤
      xs.sum * L + xs.length * d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.add_mul]
    have head := cdiv_mul_le (x * L) d
    omega

private theorem exitMass_le_weight (xs : List Atom) (h : Nat) :
    mass (counts h xs) 0 0 ≤ weight xs := by
  induction xs with
  | nil => simp [mass, counts, weight]
  | cons x xs ih =>
    have hitOne : hit x.1.val 0 0 = 1 := by simp [hit]
    simp only [mass, counts, weight, List.map_cons, List.sum_cons, hitOne, Nat.one_mul] at ih ⊢
    split <;> omega

/-- Scaling a price total back by its denominator costs at most one
ceiling unit per mask in addition to the unsigned population weight. -/
theorem priceWeightBound (K : Consts) (M : MaskIn) (c i h : Nat) (xs : List Atom) :
    let d := M.n * (16 * M.n) ^ (c + i + forced M) * (2 * K.b) ^ i * fact i
    d * (price K M c i (tab (mass (counts h xs) 15))).2 ≤ weight xs * M.law + 16 * d := by
  intro d
  let fs := tab (mass (counts h xs) 15)
  have hsum : fs.sum ≤ weight xs :=
    Nat.le_trans (Nat.le_of_eq (conserve (counts h xs))) (exitMass_le_weight xs h)
  have hlen : fs.length = 16 := by simp [fs, tab]
  have scaled := sumCdiv_mul_le fs M.law d
  rw [hlen] at scaled
  have rounded :
      d * (price K M c i fs).2 ≤ fs.sum * M.law + 16 * d := by
    simpa only [price, ← List.sum_eq_foldl_nat] using scaled
  exact Nat.le_trans rounded (Nat.add_le_add_right (Nat.mul_le_mul_right _ hsum) _)

#print axioms priceWeightBound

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
