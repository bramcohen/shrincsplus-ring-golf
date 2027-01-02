import Uniform2752InteriorJointGridEntry
import Uniform2752InteriorJointMaskTotal

/-! JointMaskSound2752. -/
namespace Uniform2752InteriorBandCore.Exact
open Uniform2752InteriorBandValue
set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem mapSuccess {α β : Type} (l : List α) (f : α → Option β) (g : α → β)
    (ok : ∀ i ∈ l, f i = some (g i)) : l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, ok x (by simp), ih (fun i h => ok i (by simp [h]))]
    rfl

private def finish (raw : List Nat) (s n : Nat) (price : List Nat → Nat × Nat) :=
  match pack raw with
  | none => none
  | some direct => (List.range n).mapM fun h =>
    let fs := read s h direct
    if fs.foldl (· + ·) 0 = (raw.getD 0 0 >>> (s*h)) % 2^s then some (price fs) else none

private theorem finishEq (raw : List Nat) (s n : Nat) (price : List Nat → Nat × Nat)
    (fs : Nat → List Nat)
    (ok : ∀ h : Nat, ∃ direct, pack raw = some direct ∧
      read s h direct = fs h ∧
      (read s h direct).foldl (· + ·) 0 = (raw.getD 0 0 >>> (s*h)) % 2^s) :
    finish raw s n price = some ((List.range n).map fun h => price (fs h)) := by
  obtain ⟨v,hv,_⟩ := ok 0
  unfold finish
  rw [hv]
  apply mapSuccess
  intro h _
  obtain ⟨u,hu,he,ht⟩ := ok h
  rw [hv] at hu
  cases Option.some.inj hu
  dsimp only
  rw [if_pos ht, he]

abbrev Profile := List (Nat × Nat) × Nat
def forced (M : MaskIn) : Nat := if M.force ≠ 0 then 1 else 0
def size (K : Consts) (M : MaskIn) := if M.support ≠ 0 then K.small else 1
def stride (K : Consts) (M : MaskIn) :=
  Nat.log2 (M.n * (16 * M.n) ^ (M.k + size K M - 2 + forced M) * 4 ^ (size K M - 1)) + 1
def width (K : Consts) (M : MaskIn) := 2 ^ (stride K M * (M.after + 1))
def factor (K : Consts) (M : MaskIn) (v : Profile) (l : Nat) :=
  let p := v.1.getD l (0,0)
  p.1 + (p.2 <<< stride K M)
def arrival (K : Consts) (M : MaskIn) (v : Profile) :=
  (List.range 4).foldl
    (fun s l => if M.support.testBit l then s + factor K M v (l+1) else s) 0
def seed (K : Consts) (M : MaskIn) (v : Profile) :=
  v.2 * (if M.force ≠ 0 then factor K M v M.force else 1)
def products (K : Consts) (M : MaskIn) (v : Profile) :=
  gridAll (size K M) (width K M) (factor K M v 0) (arrival K M v) M.k (seed K M v)
def coeff (K : Consts) (M : MaskIn) (c m : Nat) (v : Profile) :=
  seed K M v * factor K M v 0 ^ c * arrival K M v ^ m % width K M

structure Presented (K : Consts) (P : Profiles) (M : MaskIn) (X : Nat → Nat → List Atom) : Prop where
  small : ∀ g ∈ P, ∀ v ∈ g, seed K M v < width K M
  bound : ∀ c, c < M.k → ∀ m, m < size K M → ((X c m).map fun x => x.2.2).sum < 2^stride K M
  law : ∀ c, c < M.k → ∀ m, m < size K M →
    (P.map fun g => (g.map (coeff K M c m)).sum) = tab (mass (emit (2^stride K M) (X c m)) 0)

def vector (K : Consts) (P : Profiles) (M : MaskIn) (c m : Nat) :=
  let data := P.map fun g => g.foldl (fun z v => vadd z (products K M v)) []
  data.map fun g => g.getD (c * size K M + m) 0

theorem vectorEq (K : Consts) (P : Profiles) (M : MaskIn) (X : Nat → Nat → List Atom)
    (ok : Presented K P M X) (c m : Nat) (hc : c < M.k) (hm : m < size K M) :
    vector K P M c m = tab (mass (emit (2^stride K M) (X c m)) 0) := by
  rw [← ok.law c hc m hm]
  simp only [vector, List.map_map]
  apply List.map_congr_left
  intro g hg
  change (g.foldl (fun z v => vadd z (products K M v)) []).getD _ 0 = _
  rw [foldEntry (products K M)]
  have zero : ([] : List Nat).getD (c * size K M + m) 0 = 0 := by simp [List.getD]
  rw [zero, Nat.zero_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  exact gridEntry _ _ _ _ _ _ _ _ (ok.small g hg v hv) hc hm

def price (K : Consts) (M : MaskIn) (c m : Nat) (fs : List Nat) :=
  let den := M.n * (16 * M.n) ^ (c + m + forced M) * (2 * K.b) ^ m * fact m
  let z := fs.map fun t => cdiv (t * M.law) den
  ((z.zipIdx).foldl (fun s p => s + (p.1 <<< (K.field * p.2))) 0, z.foldl (· + ·) 0)

def exits (M : MaskIn) (c m : Nat) := min (c + m + forced M) M.after + 1

def ideal (K : Consts) (M : MaskIn) (X : Nat → Nat → List Atom) : MaskTab :=
  (List.range M.k).map fun c => (List.range (size K M)).map fun m =>
    (List.range (exits M c m)).map fun h =>
      price K M c m (tab (mass (counts h (X c m)) 15))

theorem getD_map_range {α : Type} (f : Nat → α) (n i : Nat) (z : α) :
    ((List.range n).map f).getD i z = if i < n then f i else z := by
  by_cases hi : i < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some, if_pos hi]
  · have hn : (List.range n)[i]? = none :=
      List.getElem?_eq_none (by simpa only [List.length_range] using Nat.le_of_not_gt hi)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hn,
      Option.map_none, Option.getD_none, if_neg hi]

/-- A read of the ideal mask table either returns the exact price entry
or follows the original zero default outside the three ranges. -/
theorem ideal_get (K : Consts) (M : MaskIn) (X : Nat → Nat → List Atom) (c h i : Nat) :
    (ideal K M X).get c h i =
      if c < M.k ∧ i < size K M ∧ h < exits M c i then
        price K M c i (tab (mass (counts h (X c i)) 15))
      else (0,0) := by
  unfold ideal MaskTab.get
  rw [getD_map_range]
  by_cases hc : c < M.k
  · rw [if_pos hc, getD_map_range]
    by_cases hi : i < size K M
    · rw [if_pos hi, getD_map_range]
      simp only [hc, hi, true_and]
    · simp only [if_neg hi, List.getD_nil, hi, false_and, and_false, if_false]
  · simp only [if_neg hc, List.getD_nil, hc, false_and, if_false]

#print axioms ideal_get

theorem maskSound (K : Consts) (P : Profiles) (M : MaskIn)
    (X : Nat → Nat → List Atom) (ok : Presented K P M X) :
    masks K P M = some (ideal K M X) := by
  change ((List.range M.k).mapM fun c => (List.range (size K M)).mapM fun m =>
    finish (vector K P M c m) (stride K M) (exits M c m) (price K M c m)) = _
  unfold ideal
  apply mapSuccess
  intro c hc
  apply mapSuccess
  intro m hm
  have hc' := List.mem_range.mp hc
  have hm' := List.mem_range.mp hm
  rw [vectorEq K P M X ok c m hc' hm']
  exact finishEq _ _ _ _ (fun h => tab (mass (counts h (X c m)) 15))
    (fun h => maskTotal (X c m) _ h (ok.bound c hc' m hm'))

#print axioms vectorEq
#print axioms maskSound
end Uniform2752InteriorBandCore.Exact
