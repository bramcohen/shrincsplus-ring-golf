import Uniform2752InteriorJointBlockProduct
import Uniform2752InteriorJointWordTable

/-! JointTokenTable2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
def pairAt (xs : List Atom) (i : Nat) :=
  (mass (counts 0 xs) 0 i, mass (counts 1 xs) 0 i)

def profile (T : Nat → List Atom) (w i : Nat) : Profile :=
  ((List.range 5).map (fun r => pairAt (T r) i), w)

theorem singleEval (xs : List Atom) (i B : Nat) (h : ∀ x ∈ xs, x.2.1 ≤ 1) :
    evalAt B i xs = (pairAt xs i).1 + (pairAt xs i).2 * B := by
  induction xs with
  | nil => simp [evalAt,pairAt,mass,counts,emit]
  | cons x xs ih =>
    have e := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    have hd : x.2.1 = 0 ∨ x.2.1 = 1 := by omega
    simp only [evalAt,pairAt,mass,counts,emit,List.map_cons,List.sum_cons] at e ⊢
    rw [e, Nat.add_mul]
    rcases hd with hz | hz <;> simp [hz, Nat.mul_assoc] <;> omega

private theorem atOne (xs : List Atom) (i : Nat) : evalAt 1 i xs ≤ weight xs := by
  induction xs with
  | nil => simp [weight,evalAt,mass,emit]
  | cons x xs ih =>
    simp only [weight,evalAt,mass,emit,List.map_cons,List.sum_cons,Nat.one_pow,Nat.mul_one] at ih ⊢
    apply Nat.add_le_add _ ih
    unfold hit
    split <;> simp

private theorem atStart (T : Nat → List Atom) (w i r : Nat) (hr : r ≤ 4) :
    (profile T w i).1.getD r (0,0) = pairAt (T r) i := by
  have lt : r < (List.range 5).length := by simp; omega
  simp [profile,List.getD,List.getElem?_eq_getElem lt]

theorem profileSize (T : Nat → List Atom) (w i r : Nat) (hr : r ≤ 4)
    (h : ∀ x ∈ T r, x.2.1 ≤ 1) :
    pairSize (profile T w i) r ≤ weight (T r) := by
  have e := atOne (T r) i
  rw [singleEval _ _ _ h, Nat.mul_one] at e
  unfold pairSize
  rw [atStart _ _ _ _ hr]
  exact e

theorem profileFactor (K : Consts) (M : MaskIn) (T : Nat → List Atom) (w i r : Nat)
    (hr : r ≤ 4) (h : ∀ x ∈ T r, x.2.1 ≤ 1) :
    evalAt (2^stride K M) i (T r) = factor K M (profile T w i) r := by
  unfold factor
  rw [atStart _ _ _ _ hr, singleEval _ _ _ h]
  simp only [Nat.shiftLeft_eq]
#print axioms singleEval
#print axioms profileSize
#print axioms profileFactor

structure Tokens {α : Type} (M : MaskIn) (l : List α) (w : α → Nat)
    (T : α → Nat → List Atom) : Prop where
  total : (l.map w).sum = M.n
  capacity : ∀ t ∈ l, ∀ r, r ≤ 4 → weight (T t r) ≤ 16*M.n
  binary : ∀ t ∈ l, ∀ r, r ≤ 4 → ∀ x ∈ T t r, x.2.1 ≤ 1

private theorem multBound {α : Type} (l : List α) (w : α → Nat) (t : α) (ht : t ∈ l) :
    w t ≤ (l.map w).sum := by
  induction l with
  | nil => simp at ht
  | cons u l ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ht with rfl | h
    · omega
    · have := ih h; omega

private theorem sumBlocks {α : Type} (M : MaskIn) (l : List α) (w : α → Nat)
    (T : α → Nat → List Atom) (c m : Nat) (hf : M.force ≤ 4)
    (h : ∀ t ∈ l, ∀ r, r ≤ 4 → weight (T t r) ≤ 16*M.n) :
    weight (l.flatMap (fun t => block M (T t) (w t) c m)) ≤
      (l.map w).sum * (16*M.n)^(c+m+forced M) * 4^m := by
  induction l with
  | nil => simp [weight]
  | cons t l ih =>
    have add (xs ys : List Atom) : weight (xs ++ ys) = weight xs + weight ys := by simp [weight]
    rw [List.flatMap_cons, add, List.map_cons, List.sum_cons, Nat.add_mul, Nat.add_mul]
    apply Nat.add_le_add _ (ih (fun s hs => h s (by simp [hs])))
    exact blockWeight M (T t) (w t) c m (fun r hr => h t (by simp) r (by omega))

theorem tokenWeight_le_volume {α : Type} (M : MaskIn) (l : List α) (w : α → Nat)
    (T : α → Nat → List Atom) (c m : Nat) (hf : M.force ≤ 4) (ok : Tokens M l w T) :
    weight (l.flatMap (fun t => block M (T t) (w t) c m)) ≤ volume M c m := by
  have h := sumBlocks M l w T c m hf ok.capacity
  rw [ok.total] at h
  exact h

#print axioms tokenWeight_le_volume

theorem tokenTable {α : Type} (K : Consts) (M : MaskIn) (l : List α) (w : α → Nat)
    (T : α → Nat → List Atom) (hn : 0 < M.n) (hk : 0 < M.k) (hs : 0 < size K M)
    (ha : 0 < M.after) (hf : M.force ≤ 4) (ok : Tokens M l w T) :
    masks K (groups (fun _ => l) (fun i t => profile (T t) (w t) i)) M =
      some (ideal K M (fun c m => trim M.after
        (l.flatMap (fun t => block M (T t) (w t) c m)))) := by
  refine wordTable K M (fun _ => l) (fun i t => profile (T t) (w t) i)
    (fun c m => l.flatMap (fun t => block M (T t) (w t) c m))
    (fun _ c m t => block M (T t) (w t) c m) ?_
  refine ⟨hn,hk,hs,ha,?_,?_,?_,?_,?_⟩
  · intro i _ t ht
    exact Nat.le_trans (multBound l w t ht) (Nat.le_of_eq ok.total)
  · intro i _ t ht _
    exact Nat.le_trans (profileSize (T t) (w t) i _ hf (ok.binary t ht _ hf))
      (ok.capacity t ht _ hf)
  · intro c _ m _
    exact tokenWeight_le_volume M l w T c m hf ok
  · intro c _ m _ i _
    exact List.Perm.refl _
  · intro c _ m _ i hi t ht
    exact blockEval K M (T t) (profile (T t) (w t) i) i (w t) c m hi rfl
      (fun r hr => profileFactor K M (T t) (w t) i r (by omega) (ok.binary t ht r (by omega)))

#print axioms tokenTable
end Uniform2752InteriorBandCore.Exact
