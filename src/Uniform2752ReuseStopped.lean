import Alias29PortAll

/-! 2,752 reuse draft: structural part of Uniform2754ChainServiceNewStopped (amine-next).
No numeral of the 2,753 profile occurs; the only change is the import (Uniform2753TopScan
is not on main and nothing here uses it), the namespace, and `autoImplicit false`.
Consumers: see specs/reuse2752-chainnew.md. -/
/- From Alias29PortAll.Mo_join, retaining the actual stopping law before the tail expansion.
   In particular this step requires no power-of-two label law. -/
namespace Uniform2752.Reuse
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Finset BigOperators
open scoped Classical
set_option autoImplicit false
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] (π : V → N) (res : ∀ b, N → Fin (2 ^ b))
def stop (b C T : ℕ) (h : Fin C ⊕ Fin C → V) :=
  tauH (eqr (res b)) (List.ofFn fun i => π (h (Sum.inl i)))
    (List.ofFn fun i => π (h (Sum.inr i))) T

def G (z : ℝ) (A B : ℕ → ℝ) (s : ℕ) := z ^ s * (A ((s+1)/2) * B (s/2))

theorem stopped [Nonempty V] (z : ℝ) (hz : 1 ≤ z) (b n T : ℕ) (l r : Shp)
    (hc : l.cap = r.cap) (A B : ℕ → ℝ) (hA : ∀ j ≤ l.cap, Mo π res z l j ≤ A j)
    (hB : ∀ j ≤ l.cap, Mo π res z r j ≤ B j) :
    Mo π res z (join b n l r) T ≤
      𝔼 h : Fin l.cap ⊕ Fin l.cap → V, G z A B (stop π res b l.cap T h) := by
  classical
  have z0 : 0 < z := by linarith
  set G : ℕ → ℝ := fun s => z ^ s * (A ((s + 1) / 2) * B (s / 2))
  set gl : ℕ → Orc N V l → ℝ := fun j o => if Goodn π res l o then z ^ lzy π res l j o else 0
  set gr : ℕ → Orc N V r → ℝ := fun j o => if Goodn π res r o then z ^ lzy π res r j o else 0
  have l0 : ∀ j o, 0 ≤ gl j o := fun j o => by simp only [gl]; split_ifs <;> positivity
  have r0 : ∀ j o, 0 ≤ gr j o := fun j o => by simp only [gr]; split_ifs <;> positivity
  set τ : List N → List N → ℕ := fun xs ys => tauH (eqr (res b)) xs ys T
  set X : (Fin l.cap ⊕ Fin l.cap → V) → List N := fun h => List.ofFn fun i => π (h (Sum.inl i))
  set Y : (Fin l.cap ⊕ Fin l.cap → V) → List N := fun h => List.ofFn fun i => π (h (Sum.inr i))
  have hτ : ∀ h, τ (X h) (Y h) ≤ l.cap + l.cap := fun h =>
    (card_filter_le _ _).trans (by simp [X, Y])
  calc Mo π res z (join b n l r) T
      = 𝔼 s : Orc N V l × Orc N V r, 𝔼 h : Inp N l ⊕ Inp N r → V,
          if Goodn π res (join b n l r) (spl N V b n l r (s, h))
          then z ^ lzy π res (join b n l r) T (spl N V b n l r (s, h)) else 0 := by
        rw [Mo, ← ex_equiv (spl N V b n l r), ex_prod]
    _ ≤ 𝔼 s : Orc N V l × Orc N V r, 𝔼 h : Fin l.cap ⊕ Fin l.cap → V,
          z ^ τ (X h) (Y h) * (gl ((τ (X h) (Y h) + 1) / 2) s.1 * gr (τ (X h) (Y h) / 2) s.2) := by
        refine ex_le_ex fun s => ?_
        by_cases hg : Goodn π res l s.1 ∧ Goodn π res r s.2
        · rw [← ex_vals π res b n l r hc s hg.1 hg.2 (fun xs ys =>
            z ^ τ xs ys * (gl ((τ xs ys + 1) / 2) s.1 * gr (τ xs ys / 2) s.2))]
          refine ex_le_ex fun h => ?_
          simp only [gl, gr, hg.1, hg.2, if_true]
          rw [← pow_add, ← pow_add]
          split_ifs
          · refine le_of_eq (congrArg (z ^ ·) ?_)
            simp only [lzy]
            rw [add_assoc]; rfl
          · positivity
        · have nz : ∀ h, ¬ Goodn π res (join b n l r) (spl N V b n l r (s, h)) := fun h hh => hg hh.1
          simp only [nz, if_false]
          rw [Finset.expect_const_zero]
          exact expect_nonneg fun h _ => mul_nonneg (by positivity) (mul_nonneg (l0 _ _) (r0 _ _))
    _ = 𝔼 h : Fin l.cap ⊕ Fin l.cap → V, z ^ τ (X h) (Y h) *
          (Mo π res z l ((τ (X h) (Y h) + 1) / 2) * Mo π res z r (τ (X h) (Y h) / 2)) := by
        rw [expect_comm]
        refine expect_congr rfl fun h _ => ?_
        rw [← mul_expect, ex_prod]
        congr 1
        simp only [← mul_expect, ← expect_mul]
        rfl
    _ ≤ 𝔼 h : Fin l.cap ⊕ Fin l.cap → V, G (τ (X h) (Y h)) := by
        refine ex_le_ex fun h => ?_
        have := hτ h
        have a1 := hA ((τ (X h) (Y h) + 1) / 2) (by omega)
        have a2 := hB (τ (X h) (Y h) / 2) (by omega)
        have m1 : 0 ≤ Mo π res z l ((τ (X h) (Y h) + 1) / 2) := expect_nonneg fun o _ => l0 _ o
        have m2 : 0 ≤ Mo π res z r (τ (X h) (Y h) / 2) := expect_nonneg fun o _ => r0 _ o
        exact mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 m2 (m1.trans a1)) (by positivity)
#print axioms stopped

/-- At a nonzero stopping step, all but the final batch contribute at most T-1.
A different threshold for each draw spends only slack at that stopping index. -/
theorem overshoot (r : N → N → Bool) (xs ys : List N) {T b : ℕ} (pos : 0 < T)
    (k : ℕ → ℕ) :
    let t := tauH r xs ys T
    (disc r xs ys t).length ≤ T-1 + b + k t +
      ∑ i ∈ range (xs.length+ys.length), ((newp r xs ys i).length - (b+k (i+1))) := by
  dsimp only
  generalize ht : tauH r xs ys T = t
  cases t with
  | zero => simp [disc]
  | succ s =>
    have h := (lt_tauH r xs ys T s).mp (by rw [ht];omega)
    have e := single_le_sum (f := fun i => (newp r xs ys i).length - (b+k (i+1)))
      (fun i _ => Nat.zero_le _) (mem_range.mpr h.1)
    rw [disc,List.length_append]
    omega

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

theorem stoppedSum (n : ℕ) (t : Ω → ℕ) (ht : ∀ o, t o ≤ n)
    (f : Ω → ℕ → ℝ) (h : ∀ i < n, (𝔼 o, if i < t o then f o i else 0) ≤ 0) :
    (𝔼 o, ∑ i ∈ range (t o), f o i) ≤ 0 := by
  have eq (o : Ω) : ∑ i ∈ range (t o), f o i =
      ∑ i ∈ range n, if i < t o then f o i else 0 := by
    rw [←sum_filter]
    have e : (range n).filter (· < t o) = range (t o) := by
      ext i
      simp only [mem_filter,mem_range]
      have := ht o
      omega
    rw [e]
  simp_rw [eq]
  rw [expect_sum_comm]
  exact sum_nonpos fun i hi => h i (mem_range.mp hi)

def pairs (n : ℕ) := ((n+1)/2)*(n/2)

theorem area (n : ℕ) : ∑ i ∈ range n, (i+1)/2 = pairs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ,ih,pairs,pairs,show (n.succ+1)/2 = n/2+1 by omega]
    change (n+1)/2*(n/2)+(n+1)/2 = (n/2+1)*((n+1)/2)
    ring

theorem disc_sum (r : N → N → Bool) (xs ys : List N) (n : ℕ) :
    ∑ i ∈ range n, (newp r xs ys i).length = (disc r xs ys n).length := by
  induction n with
  | zero => simp [disc]
  | succ n ih => rw [sum_range_succ,ih,disc,List.length_append]

theorem tangent (u v m : ℝ) (hv : 0 ≤ v) (hm : 0 ≤ m) (g : ℕ → ℝ)
    (r : N → N → Bool) (xs ys : Ω → List N) {T b C : ℕ} (pos : 0 < T)
    (k : ℕ → ℕ) (len : ∀ o, (xs o).length+(ys o).length = C)
    (line : ∀ i ≤ C, g i ≤ u + v * ((pairs i : ℝ) - m * k i))
    (fair : ∀ i < C, (𝔼 o, if i < tauH r (xs o) (ys o) T then
      (((i+1)/2:ℕ):ℝ) - m * (newp r (xs o) (ys o) i).length else 0) ≤ 0)
    (extra : ℕ → ℝ)
    (bound : ∀ i < C, (𝔼 o, (((newp r (xs o) (ys o) i).length-(b+k (i+1)):ℕ):ℝ)) ≤ extra i) :
    (𝔼 o, g (tauH r (xs o) (ys o) T)) ≤
      u + v * (m * (((T-1+b:ℕ):ℝ) + ∑ i ∈ range C, extra i)) := by
  let t := fun o => tauH r (xs o) (ys o) T
  let f := fun o i => (((i+1)/2:ℕ):ℝ) - m * (newp r (xs o) (ys o) i).length
  let e := fun o i => (((newp r (xs o) (ys o) i).length-(b+k (i+1)):ℕ):ℝ)
  have ht (o : Ω) : t o ≤ C := (card_filter_le _ _).trans (by rw [len,card_range])
  have path (o : Ω) : g (t o) ≤ u + v * ((∑ i ∈ range (t o), f o i) +
      m * (((T-1+b:ℕ):ℝ) + ∑ i ∈ range C, e o i)) := by
    refine (line _ (ht o)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hv))
    dsimp only [f,e]
    rw [sum_sub_distrib,←mul_sum,←Nat.cast_sum,←Nat.cast_sum,←Nat.cast_sum,area,disc_sum]
    have x := overshoot r (xs o) (ys o) (b:=b) pos k
    dsimp only at x
    rw [len] at x
    have y := (Nat.cast_le (α:=ℝ)).mpr x
    rw [Nat.cast_add,Nat.cast_add] at y
    change ((disc r (xs o) (ys o) (t o)).length : ℝ) ≤ _ at y
    change ((disc r (xs o) (ys o) (t o)).length : ℝ) ≤
      ((T-1+b:ℕ):ℝ) + (k (t o) : ℝ) + _ at y
    linarith only [mul_le_mul_of_nonneg_left y hm]
  refine (ex_le_ex path).trans ?_
  rw [expect_add_distrib,Fintype.expect_const,←mul_expect,expect_add_distrib,←mul_expect,
    expect_add_distrib,Fintype.expect_const,expect_sum_comm]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hv)
  have z := stoppedSum C t ht f fair
  exact (add_le_add z (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (sum_le_sum fun i hi => bound i (mem_range.mp hi))) hm)).trans_eq (zero_add _)
#print axioms overshoot
#print axioms tangent
end
end Uniform2752.Reuse

namespace Uniform2752.Reuse
open ShrincsGolfCandidate.Match Finset BigOperators
open scoped Classical
set_option autoImplicit false
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200

variable {R J : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  [Fintype J] [DecidableEq J]

def swapCell (i : J) : ((J → R) × R) ≃ ((J → R) × R) where
  toFun p := (Function.update p.1 i p.2,p.1 i)
  invFun p := (Function.update p.1 i p.2,p.1 i)
  left_inv := by rintro ⟨h,v⟩; simp
  right_inv := by rintro ⟨h,v⟩; simp

theorem averageCell (i : J) (f : (J → R) → ℝ) :
    (𝔼 h, f h) = 𝔼 h, 𝔼 v, f (Function.update h i v) := by
  have e := ex_equiv (swapCell i) (fun p : (J → R) × R => f p.1)
  rw [ex_prod,ex_prod] at e
  simpa only [Fintype.expect_const,swapCell,Equiv.coe_fn_mk] using e.symm

abbrev Tape (C : ℕ) (R : Type) := Fin C ⊕ Fin C → R

variable {C : ℕ}
def row (h : Tape C R) (side : Fin C → Fin C ⊕ Fin C) (i : ℕ) :=
  if hi : i < C then h (side ⟨i,hi⟩) else Classical.arbitrary R

def left (h : Tape C R) := (List.range C).map (row h Sum.inl)
def right (h : Tape C R) := (List.range C).map (row h Sum.inr)
def same (x y : R) := decide (x = y)
def reach (h : Tape C R) (T : ℕ) := tauH same (left h) (right h) T
def arrival (h : Tape C R) (s : ℕ) := (newp same (left h) (right h) s).length

def fresh (s : ℕ) (hs : s < C+C) : Fin C ⊕ Fin C :=
  if s%2=0 then Sum.inl ⟨s/2,by omega⟩ else Sum.inr ⟨s/2,by omega⟩

theorem priorCell (s : ℕ) (hs : s < C+C) (h : Tape C R) (v : R) (T : ℕ) :
    s < reach (Function.update h (fresh s hs) v) T ↔ s < reach h T := by
  simp only [reach,lt_tauH,left,right,List.length_map,List.length_range,
    disc_length _ _ _ C s hs.le]
  have e : (∑ i ∈ range ((s+1)/2), ∑ j ∈ range (s/2),
      if same (row (Function.update h (fresh s hs) v) Sum.inl i)
        (row (Function.update h (fresh s hs) v) Sum.inr j) then 1 else 0) =
      (∑ i ∈ range ((s+1)/2), ∑ j ∈ range (s/2),
      if same (row h Sum.inl i) (row h Sum.inr j) then 1 else 0) := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [mem_range] at hi hj
    have li : i < C := by omega
    have lj : j < C := by omega
    have a : Sum.inl (⟨i,li⟩ : Fin C) ≠ fresh s hs := by
      unfold fresh; split <;> simp <;> omega
    have b : Sum.inr (⟨j,lj⟩ : Fin C) ≠ fresh s hs := by
      unfold fresh; split <;> simp <;> omega
    simp [row,li,lj,a,b]
  rw [e]

def other (h : Tape C R) (s i : ℕ) : R :=
  if s%2=0 then row h Sum.inr i else row h Sum.inl i

theorem nowCell (s : ℕ) (hs : s < C+C) (h : Tape C R) (v : R) :
    arrival (Function.update h (fresh s hs) v) s =
      ∑ j ∈ range ((s+1)/2), if v = other h s j then 1 else 0 := by
  have tk : ∀ (H : ℕ → R) k, k ≤ C → ((List.range C).map H).take k =
      (List.range k).map H := by
    intro H k hk; rw [← List.map_take,List.take_range,min_eq_left hk]
  have gt : ∀ (H : ℕ → R) k, k < C → ((List.range C).map H)[k]? = some (H k) := by
    intro H k hk; simp [hk]
  have lt : s/2 < C := by omega
  unfold arrival newp left right
  by_cases even : s%2=0
  · rw [if_pos even,gt _ _ lt,tk _ _ (by omega),show (s+1)/2 = s/2 by omega]
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_map,List.filter_map,length_filter_range,Function.comp]
    refine sum_congr rfl fun i hi => ?_
    have li : i < C := (mem_range.mp hi).trans lt
    simp [fresh,other,even,row,lt,li,same]
  · rw [if_neg even,gt _ _ lt,tk _ _ (by omega),show (s+1)/2 = s/2+1 by omega]
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_map,List.filter_map,length_filter_range,Function.comp]
    refine sum_congr rfl fun i hi => ?_
    have li : i < C := lt_of_lt_of_le (mem_range.mp hi) lt
    simp [fresh,other,even,row,lt,li,same,eq_comm]

theorem fairCell (T : ℕ) (s : ℕ) (hs : s < C+C) :
    (𝔼 h : Tape C R, if s < reach h T then
      (((s+1)/2:ℕ):ℝ) - (Fintype.card R:ℝ) * arrival h s else 0) ≤ 0 := by
  rw [averageCell (fresh s hs)]
  refine ex_le_const fun h => ?_
  simp_rw [priorCell s hs h _ T,nowCell s hs h]
  by_cases run : s < reach h T
  · simp only [run,if_true,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [expect_sub_distrib,Fintype.expect_const,←mul_expect,expect_sum_comm]
    have nz : (Fintype.card R:ℝ) ≠ 0 := by positivity
    have avg (y : R) : (𝔼 v : R, if v = y then (1:ℝ) else 0) = (Fintype.card R:ℝ)⁻¹ := by
      simp [Finset.expect,smul_eq_mul]
    simp_rw [avg]
    rw [sum_const,card_range,nsmul_eq_mul]
    apply le_of_eq
    field_simp
    <;> ring
  · simp [run]
#print axioms fairCell
end
end Uniform2752.Reuse
