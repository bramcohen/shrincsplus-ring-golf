import Uniform2752InteriorJointDigits

/-! JointMaskTotal2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
private theorem singletonSum : ∀ j : Fin 16, (tab (hit j.val 15)).sum = hit j.val 0 0 := by
  decide +kernel

private theorem distribute (l : List Nat) (f g : Nat → Nat) (w : Nat) :
    (l.map fun i => f i * w + g i).sum = (l.map f).sum * w + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul, ih]
    omega

theorem conserve (ys : List (Fin 16 × Nat)) :
    (tab (mass ys 15)).sum = mass ys 0 0 := by
  induction ys with
  | nil => decide +kernel
  | cons y ys ih =>
    have eq : mass (y :: ys) 15 = fun i => hit y.1.val 15 i * y.2 + mass ys 15 i := by
      funext i
      simp [mass]
    rw [eq]
    change ((List.range 16).map _).sum = _
    rw [distribute _ (hit y.1.val 15) (mass ys 15)]
    change (tab (hit y.1.val 15)).sum * y.2 + (tab (mass ys 15)).sum = _
    rw [singletonSum, ih]
    simp [mass]

private theorem sumFold (l : List Nat) (n : Nat) :
    l.foldl (· + ·) n = n + l.sum := by
  induction l generalizing n with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

def read (s h : Nat) (v : List Nat) := v.map fun x => (x >>> (s*h)) % 2^s

#print axioms conserve
theorem maskTotal (xs : List Atom) (s h : Nat)
    (bound : (xs.map fun x => x.2.2).sum < 2^s) :
    let raw := tab (mass (emit (2^s) xs) 0)
    ∃ direct, pack raw = some direct ∧
      read s h direct = tab (mass (counts h xs) 15) ∧
      (read s h direct).foldl (· + ·) 0 =
        (raw.getD 0 0 >>> (s*h)) % 2^s := by
  intro raw
  refine ⟨_, invert (emit (2^s) xs), ?_⟩
  have e : read s h (tab (mass (emit (2^s) xs) 15)) = tab (mass (counts h xs) 15) := by
    simp only [tab,Uniform2752InteriorBandCore.Exact.read,List.map_map]
    apply List.map_congr_left
    exact fun i _ => readMass xs s 15 i h bound
  refine ⟨e, ?_⟩
  have z : raw.getD 0 0 = mass (emit (2^s) xs) 0 0 := by
    simp [raw,tab,List.getD]
  rw [e, sumFold, Nat.zero_add, conserve, z, readMass xs s 0 0 h bound]
#print axioms maskTotal
end Uniform2752InteriorBandCore.Exact
