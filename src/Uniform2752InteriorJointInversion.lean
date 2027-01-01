import Uniform2752InteriorBandCore

/-! JointInversion2752. -/
namespace Uniform2752InteriorBandCore.Exact

set_option autoImplicit false
set_option maxHeartbeats 1800000
def tab (f : Nat → Nat) := (List.range 16).map f

def hit (j d i : Nat) : Nat :=
  if i &&& j = i ∧ j &&& d = i &&& d then 1 else 0

def mass (xs : List (Fin 16 × Nat)) (d i : Nat) :=
  (xs.map fun x => hit x.1.val d i * x.2).sum

private theorem bits : ∀ (k : Fin 4) (i j : Fin 16),
    let b := 2 ^ k.val
    let d := b - 1
    hit j.val d i.val = hit j.val (d+b) i.val +
      (if i.val &&& b = 0 then hit j.val d (i.val ||| b) else 0) := by
  decide +kernel

theorem splitMass (xs : List (Fin 16 × Nat)) (k : Fin 4) (i : Nat) (hi : i < 16) :
    let b := 2 ^ k.val
    let d := b - 1
    mass xs d i = mass xs (d+b) i +
      (if i &&& b = 0 then mass xs d (i ||| b) else 0) := by
  intro b d
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    have h : hit x.1.val d i = hit x.1.val (d+b) i +
        (if i &&& b = 0 then hit x.1.val d (i ||| b) else 0) := bits k ⟨i,hi⟩ x.1
    simp only [mass, List.map_cons, List.sum_cons] at ih ⊢
    rw [h, Nat.add_mul, ih]
    split <;> (try simp only [Nat.zero_mul]) <;> omega

private def step (z : List Nat) (bit : Nat) : Option (List Nat) :=
  let z' := z.zipIdx.map fun p =>
    if p.2 &&& bit = 0 then (p.1, z.getD (p.2 ||| bit) 0) else (p.1, 0)
  if z'.all (fun p => p.2 ≤ p.1) then some (z'.map fun p => p.1 - p.2) else none

private theorem oneStep (xs : List (Fin 16 × Nat)) (k : Fin 4) :
    let b := 2 ^ k.val
    let d := b - 1
    step (tab (mass xs d)) b = some (tab (mass xs (d+b))) := by
  intro b d
  let f := mass xs d
  let g := mass xs (d+b)
  let z := tab f
  let ps := z.zipIdx.map fun p =>
    if p.2 &&& b = 0 then (p.1, z.getD (p.2 ||| b) 0) else (p.1, 0)
  have eq (i : Nat) (hi : i < ps.length) : ps[i].1 = g i + ps[i].2 := by
    have lt : i < 16 := by simpa [ps,z,tab] using hi
    have hb : b < 16 := (by decide : ∀ a : Fin 4, 2 ^ a.val < 16) k
    have lt' : i ||| b < (tab f).length := by
      simpa [tab] using (Nat.or_lt_two_pow (n := 4) lt hb)
    have e : (tab f).getD (i ||| b) 0 = f (i ||| b) := by
      simp only [List.getD, List.getElem?_eq_getElem lt', Option.getD_some]
      simp [tab]
    simp only [ps, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, z, e]
    have h : f i = g i + (if i &&& b = 0 then f (i ||| b) else 0) :=
      splitMass xs k i lt
    split <;> simp_all only [tab, List.getElem_map, List.getElem_range, if_true, if_false]
  have ok : ps.all (fun p => decide (p.2 ≤ p.1)) = true := by
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
    exact decide_eq_true (by rw [eq i hi]; omega)
  change (if ps.all (fun p => decide (p.2 ≤ p.1)) then
    some (ps.map fun p => p.1 - p.2) else none) = some (tab g)
  rw [if_pos ok]
  congr 1
  apply List.ext_getElem (by simp [ps,z,tab])
  intro i h₁ h₂
  simp only [tab, List.getElem_map, List.getElem_range]
  rw [eq, Nat.add_sub_cancel]

theorem invert (xs : List (Fin 16 × Nat)) :
    pack (tab (mass xs 0)) = some (tab (mass xs 15)) := by
  change [1,2,4,8].foldlM step (tab (mass xs 0)) = _
  have a : step (tab (mass xs 0)) 1 = some (tab (mass xs 1)) := oneStep xs 0
  have b : step (tab (mass xs 1)) 2 = some (tab (mass xs 3)) := oneStep xs 1
  have c : step (tab (mass xs 3)) 4 = some (tab (mass xs 7)) := oneStep xs 2
  have d : step (tab (mass xs 7)) 8 = some (tab (mass xs 15)) := oneStep xs 3
  simp [List.foldlM,a,b,c,d]
#print axioms invert
end Uniform2752InteriorBandCore.Exact
