import Uniform2754CallsPrice

/-! Resampling one position. The unused completion cells and the physical
keys of a fresh position form one independent block. -/
namespace Uniform2754.Calls.Wire
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 370000

section
variable {K V : Type} (D : K → Prop)

def refresh (h g : K → V) (k : K) := if D k then g k else h k

private def flip : ((K → V) × (K → V)) ≃ ((K → V) × (K → V)) where
  toFun t := (refresh D t.1 t.2,refresh D t.2 t.1)
  invFun t := (refresh D t.1 t.2,refresh D t.2 t.1)
  left_inv := by intro t; apply Prod.ext <;> funext k <;> by_cases h : D k <;> simp [refresh,h]
  right_inv := by intro t; apply Prod.ext <;> funext k <;> by_cases h : D k <;> simp [refresh,h]

variable [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]

theorem resample (F : (K → V) → ℝ) :
    (𝔼 h, F h) = 𝔼 h, 𝔼 g, F (refresh D h g) := by
  let f (t : (K → V) × (K → V)) := F t.1
  have e : (𝔼 h, F h) = 𝔼 t, f t := (ex_fst F).symm
  rw [e,← ex_equiv (flip D) f,ex_prod]
  rfl
end

variable (w : Width) (p : Place)

theorem in_block (i : Fin w.owners) (k : Cell)
    (a : actual p (i.castLE (width_le w)) k) : searchAt w p k := by
  have h : i.val / 2^(levels w).length < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.mul_comm,(sizes w).2]
    exact i.isLt
  have t : At p 0 i.val k := At.base (o:=i.castLE (width_le w)) (.inl a)
  left
  rcases (show i.val / 2^(levels w).length = 0 ∨ i.val / 2^(levels w).length = 1 by
    exact (show ∀ n : ℕ, n < 2 → n = 0 ∨ n = 1 by omega) _ h)
    with e|e
  · exact .inl ⟨0,_,t,Nat.zero_le _,e⟩
  · exact .inr ⟨0,_,t,Nat.zero_le _,e⟩

def newDraw (h g : Draw) := refresh (searchAt w p) h g

theorem new_tape (x : Bases) (h g : Draw) :
    tape w p x (newDraw w p h g) = tape w p x g :=
  (searchReader w p x).localRead _ _ fun _ hk => if_pos hk

theorem new_exception (x : Bases) (h g : Draw) :
    exception w p x (newDraw w p h g) ↔ exception w p x g := by
  rw [exception,exception,new_tape]
  apply or_congr Iff.rfl
  apply exists_congr
  intro i
  let o := i.castLE (width_le w)
  have e := (raw p w o (x o).1 (x o).2).localRead (newDraw w p h g) g
    (fun k hk => if_pos (in_block w p i k hk))
  exact iff_of_eq (congrArg (bundleBad w) e)

def Outside {A : Type} (f : Draw → A) : Prop :=
  ∀ h g, f (newDraw w p h g) = f h

theorem earlier {v : Width} {q : Place} (ne : p ≠ q) (x : Bases) :
    Outside w p (tape v q x) := by
  intro h g
  exact (searchReader v q x).localRead _ _
    fun k hk => if_neg (fun h => fresh_positions ne k h hk)

theorem fixed_input {A : Type} (z : A) : Outside w p (fun _ => z) := fun _ _ => rfl

#print axioms resample
#print axioms new_exception
#print axioms earlier
end
end Uniform2754.Calls.Wire
