import Uniform2754Weighted
/- Adapted from shrincs.golf 1803805f Match/UnsentTab60A and CostRoot.
   Only the independent-list model is used here. -/
namespace Uniform2754.Owner
open Finset Alias29.SearchCost ShrincsGolfCandidate.Match
noncomputable section
lemma t0_tb : Tb t0 := ⟨fun i hi => by
  have : t0.length = 513 := List.length_replicate
  rw [t0_get i (by omega), t0_get (i + 1) (by omega)], t0_get 0 (by omega)⟩
def fill (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ) (fun _ x => [x])
    (fun _ ih i x => x :: fn (Nat.succ i) fun j =>
      fn (f j) fun y => fn (cond (Nat.ble x y) y x) (ih j)) n

def row (f : ℕ → ℕ) (n : ℕ) := fill f n 0 S

private lemma fill_spec (f : ℕ → ℕ) (n i x : ℕ) :
    (fill f n i x).length = n+1 ∧ (fill f n i x).getD 0 0 = x ∧
    Mon (fill f n i x) ∧ ∀ j, 0 < j → j ≤ n → f (i+j) ≤ (fill f n i x).getD j 0 := by
  induction n generalizing i x with
  | zero =>
    change [x].length = _ ∧ [x].getD 0 0 = x ∧ Mon [x] ∧ _
    refine ⟨rfl,rfl,fun j hj => ?_,fun j h h' => by omega⟩
    simp at hj
  | succ n ih =>
    let y := cond (Nat.ble x (f (i+1))) (f (i+1)) x
    have e : x ≤ y ∧ f (i+1) ≤ y := by
      unfold y
      cases h : Nat.ble x (f (i+1))
      · have : ¬ x ≤ f (i+1) := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; contradiction
        exact ⟨le_rfl, (lt_of_not_ge this).le⟩
      · exact ⟨Nat.le_of_ble_eq_true h,le_rfl⟩
    have eq : fill f (n+1) i x = x :: fill f n (i+1) y := rfl
    obtain ⟨len,head,mono,bound⟩ := ih (i+1) y
    rw [eq]
    refine ⟨by rw [List.length_cons,len], rfl, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => rw [List.getD_cons_zero, List.getD_cons_succ, head]; exact e.1
      | succ j =>
        rw [List.getD_cons_succ, List.getD_cons_succ]
        rw [List.length_cons] at hj
        exact mono j (by omega)
    · intro j hj hu
      cases j with
      | zero => omega
      | succ j =>
        rw [List.getD_cons_succ]
        by_cases h : j = 0
        · subst j; rw [head]; exact e.2
        rw [show i+(j+1) = i+1+j by omega]
        exact bound j (by omega) (by omega)

theorem row_ok (f : ℕ → ℕ) (n : ℕ) :
    Tb (row f n) ∧ (row f n).length = n+1 ∧
      ∀ j, 0 < j → j ≤ n → f j ≤ (row f n).getD j 0 := by
  obtain ⟨len,head,mono,bound⟩ := fill_spec f n 0 S
  exact ⟨⟨mono,head⟩,len,fun j hj hu => by simpa [row] using bound j hj hu⟩

def Bounds (b C n : ℕ) (z : ℝ) (A B D : List ℕ) : Prop :=
  Tb D ∧ n < D.length ∧ ∀ j < D.length,
    rhs (2*C) b (cost z A B) j ≤ (D.getD j 0 : ℝ) / S

theorem of_bound {b C n : ℕ} {z : ℝ} {A B : List ℕ} (a : Tb A) (d : Tb B)
    {f : ℕ → ℕ} (hf : ∀ T, 0 < T → T ≤ n → rhs (2*C) b (cost z A B) T ≤ (f T : ℝ) / S) :
    Bounds b C n z A B (row f n) := by
  obtain ⟨h,len,dom⟩ := row_ok f n
  refine ⟨h,by omega,fun j hj => ?_⟩
  cases j with
  | zero =>
    have : ∀ t, pr2 b 0 t = 0 := fun t => by
      simp [pr2, ShrincsGolfCandidate.Match.pT, ShrincsGolfCandidate.Match.pr]
    simp only [rhs, this, zero_mul, sum_const_zero, add_zero]
    rw [cost, show (0+1)/2 = 0 from rfl, a.2, d.2, h.2, div_self S_pos.ne']
    norm_num
  | succ j =>
    exact (hf _ (by omega) (by omega)).trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (dom _ (by omega) (by omega))) S_pos.le)
/-- At width zero every edge matches. Stop at the first product reaching
the demand, or at the last grid point if the list is exhausted. -/
def allPairs (T p : ℕ) := cond (Nat.ble T p) 0 W

def zeroCost (l : Pl) (T : ℕ) :=
  (run (allPairs T) (lastG l 0) l W 0 + W - 1) / W

open ShrincsGolfCandidate.Match (pr pT cnt)

lemma allPairs_ok (T s : ℕ) :
    pr2 0 T s ≤ (allPairs T (Ky Nat.mul s) : ℝ) / W := by
  unfold allPairs
  cases h : Nat.ble T (Ky Nat.mul s)
  · rw [cond_false, div_self W_pos.ne']
    exact pr2_le _ _ _
  · have hh : ¬ (s+1)/2 * (s/2) < T := not_lt.mpr (Nat.le_of_ble_eq_true h)
    have one : ∀ a b : Fin 1, (a = b) ↔ True := by decide
    simp [pr2,pT,pr,cnt,one,hh]

theorem zero_ok {N T : ℕ} {G : ℕ → ℝ} {l : Pl}
    (hn : 2 ≤ N) (hm : ∀ s < N, G s ≤ G (s+1)) (hg : Sq Nat.mul N G 2 l) :
    rhs N 0 G T ≤ (zeroCost l T : ℝ) / S := by
  have inv := run_ok hm (pr2_anti 0 T) (fun s _ => allPairs_ok T s)
    (lastG_ok 0 hg (Or.inr hn)) Kmul_le l 0 0 W 0 (hg.okp Kmul_lt le_rfl (by decide))
    (by decide) (Nat.zero_le _) (by rw [div_self W_pos.ne']; exact pr2_le _ _ _)
  apply rhs_of_inv inv
  unfold zeroCost
  generalize run _ _ _ _ _ = n
  have h := Nat.lt_mul_div_succ (n + W - 1) (by decide : 0 < W)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm W] at h
  omega

def zeroRow (z C n : ℕ) (A B : List ℕ) :=
  row (zeroCost (grid Nat.mul z C A B)) n

theorem zeroRow_ok {C n zn : ℕ} {z : ℝ} {A B : List ℕ}
    (hz : 1 ≤ z) (hu : z * S ≤ zn) (a : Tb A) (d : Tb B)
    (hc : 0 < C) (ha : C < A.length) (hd : C < B.length) :
    Bounds 0 C n z A B (zeroRow zn C n A B) :=
  of_bound a d fun _ _ _ => zero_ok (by omega) (cost_mono hz a.1 d.1 ha hd)
    (grid_ok Nat.mul (zero_le_one.trans hz) hu hc ha hd)

open ShrincsGolfCandidate.Match.Weighted (Bound join_bound tip_bound)
theorem Bounds.weighted {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ} {b n C k : ℕ}
    {l r : Shp} {A B D : List ℕ} {w : ℕ → ℕ}
    (h : Bounds b C n (z ^ w k) A B D) (hz : 1 ≤ z) (ha : Tb A) (hb : Tb B)
    (la : C < A.length) (lb : C < B.length) (hl : l.cap = C) (hr : r.cap = C)
    (bal : BalAt π res (.join b n l r))
    (bl : Bound π res w z l k A) (br : Bound π res w z r k B) :
    Bound π res w z (.join b n l r) (k+1) D := by
  subst C
  intro T ht
  exact (join_bound π res w hz b n k T l r bal.1 hr.symm ha.1 hb.1 la lb bl br).trans
    (h.2.2 T (lt_of_le_of_lt ht h.2.1))

def rate : ℕ := 18446798701602677395
def ftsWeight (k : ℕ) := if k < 2 then 8 else 1
def mHalfCap : ℕ → ℕ | 4 => 25 | 5 => 17 | _ => 15
def ownerCap : ℕ → ℕ | 4 => 616 | 5 => 274 | _ => 211
def ownerShape (u : ℕ) : Shp :=
  let h := Shp.join 0 (mHalfCap u) (.tip 5) (.tip 5)
  .join 0 (ownerCap u) h h
/-- The extra guard calls are charged in the two zero-width joins.
The parent at width eight will pay one block per owner. -/
def halfRow (u : ℕ) := zeroRow (pwU rate 4 8) 5 (mHalfCap u) t0 t0
def ownerRow (u : ℕ) := zeroRow (pwU rate 4 8) (mHalfCap u) (ownerCap u)
  (halfRow u) (halfRow u)

theorem owner_bd {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ}
    (hz : 1 ≤ z) (hu : z * S ≤ rate) (u : ℕ) (bal : BalAt π res (ownerShape u)) :
    Tb (ownerRow u) ∧ ownerCap u < (ownerRow u).length ∧
      Bound π res ftsWeight z (ownerShape u) 2 (ownerRow u) := by
  have t : 5 < t0.length := by rw [t0, List.length_replicate]; decide
  have pos : 0 < mHalfCap u := by unfold mHalfCap; split <;> decide
  have q := tip_bound π res ftsWeight z 0 5 (by decide)
  have h : Bounds 0 5 (mHalfCap u) (z ^ ftsWeight 0) t0 t0 (halfRow u) :=
    zeroRow_ok (one_le_pow₀ hz) (pwU_ge (zero_le_one.trans hz) hu 4 8 (by decide))
      t0_tb t0_tb (by decide) t t
  have half : Bound π res ftsWeight z (.join 0 (mHalfCap u) (.tip 5) (.tip 5)) 1 (halfRow u) :=
    h.weighted hz t0_tb t0_tb t t rfl rfl bal.2.1 q q
  have own : Bounds 0 (mHalfCap u) (ownerCap u) (z ^ ftsWeight 1)
      (halfRow u) (halfRow u) (ownerRow u) :=
    zeroRow_ok (one_le_pow₀ hz) (pwU_ge (zero_le_one.trans hz) hu 4 8 (by decide))
      h.1 h.1 pos h.2.1 h.2.1
  exact ⟨own.1, own.2.1, own.weighted hz h.1 h.1 h.2.1 h.2.1 rfl rfl bal half half⟩


end
end Uniform2754.Owner
