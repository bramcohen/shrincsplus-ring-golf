import Uniform2752ProductSupport
import Uniform2752FinalPProductPairsV2
import Uniform2752FinalPProductCellCommon

namespace Uniform2752ProductFold
open Uniform2754.ChainDetailed Uniform2754.ChainDetailed.Product
open Uniform2754.ChainCompact Short2755.Primary.RootGame
open Short2755.Primary.RateAudit Short2755.Primary.RootGame.Alias29
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
noncomputable section

def entry (i : Nat) (x : ℚ) := (i, x.num.toNat, x.den)
def row (u q s : Nat) :=
  let f := analyticQuotaU u q s
  [entry 0 (f 0), entry 1 (f 1), entry 2 (f 2), entry 3 (f 3)]

theorem fraction (x : ℚ) (hx : 0 ≤ x) :
    (x.num.toNat : ℚ) / x.den = x := by
  have cast : (x.num.toNat : ℚ) = (x.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
  rw [cast, Rat.num_div_den]

theorem quota_ok (k : Fin 3) (q : Nat) (lo : 2 ≤ q) (hi : q ≤ 28) :
    checkQuotaTable (Event.width k) q (row (Event.width k) q) = true := by
  unfold checkQuotaTable
  apply List.all_eq_true.mpr
  intro s _
  have f := fun v => fraction _ (analyticQuotaU_nonneg k lo hi s v)
  simp [checkQuotaRow, row, entry, Rat.den_nz, f] <;> rfl

theorem quota_seen (q s : Nat) (u : Nat) :
    row u q s = row u q (2 * max 1 (s / 2)) := by
  have eq : max 1 (2 * max 1 (s / 2) / 2) = max 1 (s / 2) := by omega
  simp only [row, analyticQuotaU, quotaStepWt, tauIdx, eq]

theorem early (r v : Nat) (h : Int) :
    cl (cl r v) h ≤ cl r (h + v) := by
  unfold cl
  split_ifs <;> omega

theorem early_cost (V : Page) (anti : AntiLane V) (j : Nat) (s : Mix.State)
    (r v : Nat) (E : Nat → ℚ) (nn : ∀ i, 0 ≤ E i) :
    laneMix V j s r v E ≤ laneMix V j s (cl r v) 0 E := by
  unfold laneMix
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  refine mul_le_mul_of_nonneg_left (anti.le j s ?_ (cl_le _ _)) (nn _)
  simpa only [Nat.cast_zero, add_zero] using early r v (((i : Int)+1)-5)

#print axioms fraction
#print axioms quota_ok
#print axioms quota_seen
#print axioms early
#print axioms early_cost

section Guard
open Uniform2754.ChainDetailed.Product.CellCommon Uniform2754.ChainCompact.Mix

def trial (row : List Nat) (p : Nat) :=
  match row with
  | [a,b,c,d,e] =>
    let u := 79872-p
    [u*a, p*a+u*b, p*b+u*c, p*c+u*d, p*d+79872*e]
  | _ => row

theorem mass (rates : List Nat) (a b c d e : Nat)
    (ok : ∀ p ∈ rates, p ≤ 79872) :
    ∃ A B C D E : Nat,
      rates.foldl trial [a,b,c,d,e] = [A,B,C,D,E] ∧
      A+B+C+D+E = 79872^rates.length * (a+b+c+d+e) := by
  induction rates generalizing a b c d e with
  | nil => exact ⟨a,b,c,d,e,rfl,by simp⟩
  | cons p ps ih =>
    have hp := ok p (by simp)
    have eq : p+(79872-p) = 79872 := by omega
    obtain ⟨A,B,C,D,E,ev,ht⟩ := ih ((79872-p)*a) (p*a+(79872-p)*b)
      (p*b+(79872-p)*c) (p*c+(79872-p)*d) (p*d+79872*e)
      (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    refine ⟨A,B,C,D,E,ev,?_⟩
    rw [ht, List.length_cons, pow_succ, mul_assoc]
    apply congrArg (fun z : Nat => 79872^ps.length * z)
    calc
      _ = (p+(79872-p))*(a+b+c+d)+79872*e := by ring
      _ = _ := by rw [eq, Nat.mul_add 79872 (a+b+c+d) e]

theorem arrival_mass (h w f : Nat) :
    ∃ A B C D E : Nat,
      arrivals h w f = [A,B,C,D,E] ∧
      A+B+C+D+E = 79872^(h+w+f) := by
  let rates := List.replicate h 1920 ++ List.replicate w 480 ++ List.replicate f 240
  have ok : ∀ p ∈ rates, p ≤ 79872 := by
    intro p hp
    simp [rates] at hp
    omega
  obtain ⟨A,B,C,D,E,ev,ht⟩ := mass rates 1 0 0 0 0 ok
  refine ⟨A,B,C,D,E,?_,by simpa [rates] using ht⟩
  unfold arrivals
  exact ev

theorem same_blocked (q : Nat) (g : NatBank) (s t : State) (r : Nat)
    (hk : s.k = t.k) (hb : s.x+s.y = t.x+t.y)
    (hh : s.h = t.h) (hw : s.w = t.w) :
    guardNumWith q g s r = guardNumWith q g t r ∧
    guardDen q s = guardDen q t := by
  have eq : q-s.k-s.x-s.y-s.h = q-t.k-t.x-t.y-t.h := by omega
  simp only [guardNumWith, guardDen, eq]
  simp [hk,hh,hw]

theorem flat_guard (q : Nat) (g : NatBank) (s : State) (r z y : Nat)
    (hs : Mix.count s ≤ q)
    (flat : ∀ i, i < 5 → g.get (guardIdx s.k i r) = z) :
    guardNumWith q g s r ≤ y * guardDen q s ↔ z ≤ y * (1 <<< 204) := by
  let n := q-s.k-s.x-s.y-s.h
  have len : s.h+s.w+(n-s.w) = n+s.h := by
    unfold n
    unfold Mix.count at hs
    omega
  obtain ⟨A,B,C,D,E,ev,ht⟩ := arrival_mass s.h s.w (n-s.w)
  rw [len] at ht
  have eq : guardNumWith q g s r = z * 79872^(n+s.h) := by
    unfold guardNumWith
    dsimp only
    rw [ev, ← ht]
    rw [show List.range 5 = [0,1,2,3,4] from rfl]
    simp only [List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left,
      List.sum_cons, List.sum_nil]
    rw [flat 0 (by decide), flat 1 (by decide), flat 2 (by decide),
      flat 3 (by decide), flat 4 (by decide)]
    ring
  rw [eq]
  unfold guardDen
  dsimp only
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right_iff (by positivity : 0 < (79872:Nat)^(n+s.h))

#print axioms mass
#print axioms arrival_mass
#print axioms same_blocked
#print axioms flat_guard

end Guard

structure Row where
  pay : ℚ
  items : List Item

def Safe (D : Sparse) (j : Nat) (a : Row) : Prop :=
  ∀ it ∈ a.items, 0 ≤ it.wt ∧
    ∀ p ∈ it.succ, D (j+1) p.1 ∧ ∀ i, 0 ≤ p.2 i

theorem local_le (D : Sparse) (j r : Nat) (a : Row) (ok : Safe D j a)
    (X V : Page) (le : ∀ s, D (j+1) s → ∀ i, i ≤ 48 → X (j+1) s i ≤ V (j+1) s i) :
    stepSum X (j+1) r a.pay a.items ≤ stepSum V (j+1) r a.pay a.items := by
  unfold stepSum
  refine add_le_add le_rfl (List.sum_le_sum ?_)
  intro it hit
  obtain ⟨wt, edges⟩ := ok it hit
  unfold Item.value
  refine mul_le_mul_of_nonneg_left (List.sum_le_sum ?_) wt
  intro p hp
  obtain ⟨hs, nn⟩ := edges p hp
  unfold laneMix
  refine add_le_add (mul_le_mul_of_nonneg_left (le _ hs 0 (by decide)) (nn 0))
    (Finset.sum_le_sum fun i _ => ?_)
  exact mul_le_mul_of_nonneg_left (le _ hs _ (cl_le _ _)) (nn _)

theorem stopped (D : Sparse) (A : Nat → Mix.State → Row) (X V : Page)
    (guard : ∀ s, D 11 s → ∀ r, r ≤ 48 → X 11 s r ≤ V 11 s r)
    (safe : ∀ j, j < 11 → ∀ s, D j s → Safe D j (A j s))
    (tree : ∀ j, j < 11 → ∀ s, D j s → ∀ r, r ≤ 48 →
      2^68 * X j s r ≤ stepSum X (j+1) r (A j s).pay (A j s).items)
    (check : ∀ j, j < 11 → ∀ s, D j s → ∀ r, r ≤ 48 →
      StepHolds V j s r (A j s).pay (A j s).items) :
    ∀ j, j ≤ 11 → ∀ s, D j s → ∀ r, r ≤ 48 → X j s r ≤ V j s r := by
  suffices aux : ∀ n j : Nat, j+n = 11 → ∀ s, D j s → ∀ r, r ≤ 48 → X j s r ≤ V j s r by
    intro j hj
    exact aux (11-j) j (by omega)
  intro n
  induction n with
  | zero =>
    intro j hj
    have : j = 11 := by omega
    subst j
    exact guard
  | succ n ih =>
    intro j hj s hs r hr
    have lt : j < 11 := by omega
    have mon := local_le D j r (A j s) (safe j lt s hs) X V (ih (j+1) (by omega))
    have upper := check j lt s hs r hr
    unfold StepHolds at upper
    exact le_of_mul_le_mul_left ((tree j lt s hs r hr).trans (mon.trans upper))
      (by norm_num : (0:ℚ) < 2^68)

def root (k : Nat) : Mix.State := ⟨k,0,0,0,0⟩
def readFee (u : Nat) (X : Page) (k : Nat) :=
  if u = 16 then X 0 (root k) 16
  else (15 * X 0 (root k) 16 + 67 * X 0 (root k) 17) / 82

def entryMix (q u : Nat) (T : Nat → ℚ) (L : Nat → ℚ) :=
  ∑ i ∈ range q,
    let k := i+1
    let prob : ℚ := ((q.choose k : ℚ) * ((u-1 : Nat) : ℚ)^(q-k)) / (u:ℚ)^q
    prob * (if 8 < k then T k / 2^244 else (39/40 : ℚ)^(q-k) * L k / 2^172)

theorem mix_le (q u : Nat) (T B L U : Nat → ℚ)
    (high : ∀ k, 8 < k → k ≤ q → T k ≤ B k)
    (low : ∀ k, 1 ≤ k → k ≤ min q 8 → L k ≤ U k) :
    entryMix q u T L ≤ entryMix q u B U := by
  unfold entryMix
  refine Finset.sum_le_sum fun i hi => ?_
  have hiq := Finset.mem_range.mp hi
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split
  · exact div_le_div_of_nonneg_right (high _ (by omega) (by omega)) (by positivity)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (low _ (by omega) (by omega)) (by positivity))
      (by positivity)

theorem fee_le (u k : Nat) (X V : Page)
    (h : ∀ r, r ≤ 48 → X 0 (root k) r ≤ V 0 (root k) r) :
    readFee u X k ≤ readFee u V k := by
  unfold readFee
  split
  · exact h _ (by decide)
  · exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (h 16 (by decide)) (by norm_num))
        (mul_le_mul_of_nonneg_left (h 17 (by decide)) (by norm_num))) (by norm_num)

#print axioms local_le
#print axioms stopped
#print axioms mix_le
#print axioms fee_le

end
end Uniform2752ProductFold
