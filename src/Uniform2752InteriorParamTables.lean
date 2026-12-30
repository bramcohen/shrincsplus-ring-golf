import Uniform2752InteriorParamGuard

/-! Bounded tables for all strict guard coefficients, independent of the price.
See InteriorSeeded2752.md. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Contacts.GuardMask PhysicalRanks
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

structure MaskTables (t : Column) (C D : ℕ → ℕ → ℕ) : Prop where
  start : ∀ i < 16, C 0 i = e0 i
  step : ∀ c < 12, ∀ z < 16, C (c+1) z = conv (C c) (cnt (centerMask t)) z
  last : ∀ i < 16, D 0 i = if i = 15 then 1 else 0
  back : ∀ h < 4, ∀ i < 16, D (h+1) i = ∑ j ∈ range 16,
    cnt (outerMask t) j * (if i ||| j = i then 0 else D h (i ||| j))

variable {t : Column} {C D : ℕ → ℕ → ℕ}

theorem centerHistogram (t : Column) (c i : ℕ) :
    cnt (orTuple (centerMask t) (n := c)) i =
      (fun v => conv v (cnt (centerMask t)))^[c] e0 i := by
  let m := centerMask t
  have u := cnt_stages (fun _ : Unit => (0 : ℕ)) m (fun _ => by norm_num)
    (fun _ => mask_lt _ _) c i
  have start : cnt (fun _ : Unit => (0 : ℕ)) = e0 := by
    funext z
    unfold cnt e0
    split <;> simp_all [eq_comm]
  rw [start] at u
  have k : (fun p : Unit × (Fin c → Column) => (0 : ℕ) ||| orTuple m p.2) =
      fun p => orTuple m ((Equiv.uniqueProd (Fin c → Column) Unit) p) := by
    funext p
    simp
  rw [k,cnt_congr] at u
  exact u

theorem MaskTables.forward (a : MaskTables t C D) (c : ℕ) (hc : c ≤ 12) (i : ℕ) (hi : i < 16) :
    C c i = cnt (orTuple (centerMask t) (n := c)) i := by
  rw [centerHistogram]
  induction c generalizing i with
  | zero => exact a.start i hi
  | succ c ih =>
    rw [a.step c hc i hi,Function.iterate_succ_apply']
    unfold conv
    refine sum_congr rfl fun j hj => ?_
    rw [ih (Nat.le_of_succ_le hc) j (mem_range.mp hj)]

theorem MaskTables.backward (a : MaskTables t C D) (h : ℕ) (hh : h ≤ 4) (i : ℕ) (hi : i < 16) :
    D h i = finishStrict (cnt (outerMask t)) h i := by
  induction h generalizing i with
  | zero => exact a.last i hi
  | succ h ih =>
    rw [a.back h hh i hi,finishStrict]
    refine sum_congr rfl fun j hj => ?_
    have small : i ||| j < 16 := Nat.or_lt_two_pow (n := 4) hi (mem_range.mp hj)
    rw [ih (Nat.le_of_succ_le hh) _ small]

def tabulated (A B : Column → ℕ → ℕ → ℕ) (c h : ℕ) :=
  ∑ t : Column, ∑ i ∈ range 16, A t c i * B t h i

theorem tables_exact {A B : Column → ℕ → ℕ → ℕ} (checks : ∀ t, MaskTables t (A t) (B t))
    {c h : ℕ} (hc : c ≤ 12) (hh : h ≤ 4) : tabulated A B c h = strictTotal c h := by
  unfold tabulated strictTotal strictRow
  refine sum_congr rfl fun t _ => sum_congr rfl fun i hi => ?_
  rw [(checks t).forward c hc i (mem_range.mp hi),(checks t).backward h hh i (mem_range.mp hi)]

#print axioms centerHistogram
#print axioms MaskTables.forward
#print axioms MaskTables.backward
#print axioms tables_exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
