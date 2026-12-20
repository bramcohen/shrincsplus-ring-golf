import Uniform2754HighSourceOrderedEventOrdGasFamilies
import Uniform2754HighSourceOrderedEventOrdForestMomentPlan

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

/-- The auxiliary certificate uses site and run prices that vary at
each date. The edge ending at t takes the parameters at t. -/
structure Chain where
  d : Schedule
  factor : ℕ → ℝ
  run : ℕ → ℝ
  hit : ℕ → ℝ
  site : ℕ → ℝ
  gamma : ℕ → ℝ
  hfactor : ∀ t, 0 ≤ factor t
  hrun : ∀ t, 1 ≤ run t
  hhit : ∀ t, 1 ≤ hit t
  hsite : ∀ t, 1 ≤ site t
  hgamma : ∀ t, 1 ≤ gamma t

namespace Chain
variable (D : Chain)

def edge (t : ℕ) (S T : Slice) := D.d.edge t S T * D.factor t ^ T.card
def potential (s : ℕ) (S : Slice) (l : List ℕ) :=
  slicePot (D.run s) (D.site s) (D.hit s) S (D.d.region s) l
def activity (t : ℕ) (S : Slice) :=
  siteAct (D.site t * D.factor t) (D.d.B t) (D.d.orph t) (D.d.rootKid t) S
def mass (path : ℕ → Slice) : ℕ → ℕ → Slice → ℝ
  | 0, _, _ => 1
  | n+1, s, S => D.edge (s+1) S (path (s+1)) * mass path n (s+1) (path (s+1))
def normalizer (n s : ℕ) := ∏ i ∈ range n, D.gamma (s+i+1)

def Step (s : ℕ) (S : Slice) (l : List ℕ) :=
  gasZ (D.run (s+1) * D.d.w (s+1)) (D.hit (s+1)) (D.activity (s+1) S)
    (D.d.region (s+1)) nxtRS ≤ D.gamma (s+1) * D.potential s S l

theorem edge_nonneg (t : ℕ) (S T : Slice) : 0 ≤ D.edge t S T :=
  mul_nonneg (D.d.edge_nonneg t S T) (pow_nonneg (D.hfactor t) _)

theorem edge_empty (t : ℕ) (S : Slice) : D.edge t S ∅ = 1 := by
  simp [edge,Schedule.edge_empty]

theorem edge_potential (t : ℕ) (S T : Slice) {l : List ℕ} (h : nxtRS T = some l) :
    D.edge t S T * D.potential t T l =
      gasWt (D.run t * D.d.w t) (D.hit t) (D.activity t S) (D.d.region t) T l := by
  have hl := (nxtRS_eq_some.mp h).1
  have hf : ¬ IsFull T := by intro hf; rw [runsOf_of_full hf] at hl; cases hl
  have ha : D.activity t S = fun x =>
      (D.site t * D.factor t) * siteAct 1 (D.d.B t) (D.d.orph t) (D.d.rootKid t) S x := by
    funext x
    unfold activity siteAct
    split_ifs <;> ring
  unfold edge Schedule.edge potential slicePot gasWt
  rw [h,listPot_eq_pow,runsOf_sum hf hl,ha,prod_mul_distrib,prod_const,mul_pow,mul_pow]
  dsimp only
  ring

theorem normalizer_succ (n s : ℕ) :
    D.normalizer (n+1) s = D.gamma (s+1) * D.normalizer n (s+1) := by
  unfold normalizer
  rw [prod_range_succ', mul_comm]
  simp only [Nat.add_zero, Nat.add_right_comm s 1, Nat.add_assoc]

theorem normalizer_nonneg (n s : ℕ) : 0 ≤ D.normalizer n s :=
  prod_nonneg fun _ _ => zero_le_one.trans (D.hgamma _)

theorem terminal (s : ℕ) (S : Slice) (l : List ℕ) : 1 ≤ D.potential s S l := by
  unfold potential slicePot
  rw [listPot_eq_pow]
  exact one_le_mul_of_one_le_of_one_le (one_le_xiW (D.hhit _) _ _)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (D.hrun _)) (one_le_pow₀ (D.hsite _)))

variable {ι : Type} (path : ι → ℕ → Slice)

theorem total_le (n s : ℕ) (F : Finset ι) (S : Slice) (l : List ℕ)
    (hs : runsOf S = some l) (hinj : Schedule.Separate path F n s)
    (hfirst : 0 < n → D.Step s S l)
    (hsteps : ∀ i, s < i → i < s+n → ∀ T l, runsOf T = some l → D.Step i T l) :
    ∑ i ∈ F, D.mass (path i) n s S ≤ D.normalizer n s * D.potential s S l := by
  induction n generalizing s F S l with
  | zero =>
    have hc : F.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
      hinj i hi j hj (fun t ht ht' => by omega)
    simp only [mass, sum_const, nsmul_eq_mul, mul_one, normalizer, range_zero, prod_empty, one_mul]
    exact le_trans (by exact_mod_cast hc : (F.card:ℝ) ≤ 1) (D.terminal s S l)
  | succ n ih =>
    rw [← sum_fiberwise F (fun i => path i (s+1)), normalizer_succ]
    have hn := D.normalizer_nonneg n (s+1)
    refine le_trans ?_ (show gasZ (D.run (s+1) * D.d.w (s+1)) (D.hit (s+1)) (D.activity (s+1) S)
        (D.d.region (s+1)) nxtRS * D.normalizer n (s+1) ≤ _ from
      (mul_le_mul_of_nonneg_right (hfirst (by omega)) hn).trans (le_of_eq (by ring)))
    unfold gasZ
    rw [sum_mul]
    refine sum_le_sum fun T _ => ?_
    let G := F.filter fun i => path i (s+1) = T
    have eq : (∑ i ∈ G, D.mass (path i) (n+1) s S) =
        D.edge (s+1) S T * ∑ i ∈ G, D.mass (path i) n (s+1) T := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi => by rw [mass,(mem_filter.mp hi).2]
    rw [eq]
    cases ht : nxtRS T with
    | none => simp [edge, Schedule.edge, ht]
    | some l' =>
      have hin : Schedule.Separate path G n (s+1) := by
        intro i hi j hj he
        obtain ⟨hi,ei⟩ := mem_filter.mp hi
        obtain ⟨hj,ej⟩ := mem_filter.mp hj
        apply hinj i hi j hj
        intro t hlo hhi
        by_cases e : t = s+1
        · rw [e,ei,ej]
        exact he t (by omega) (by omega)
      have hl := (nxtRS_eq_some.mp ht).1
      have hi := ih (s+1) G T l' hl hin
        (fun hn => hsteps (s+1) (by omega) (by omega) T l' hl)
        (fun i h1 h2 => hsteps i (by omega) (by omega))
      refine (mul_le_mul_of_nonneg_left hi (D.edge_nonneg _ _ _)).trans ?_
      dsimp only
      rw [← D.edge_potential _ _ _ ht]
      exact le_of_eq (by ring)

theorem empty_mass (n s : ℕ) (S : Slice) :
    D.mass (fun _ => ∅) n s S = 1 := by
  induction n generalizing s S with
  | zero => rfl
  | succ n ih => rw [mass,edge_empty,one_mul,ih]

theorem middle_le (roots : ℕ → Slice) (N : ℕ) (hfirst : D.Step 9 ∅ [])
    (hsteps : ∀ i, 9 < i → i < 45 → ∀ T l, runsOf T = some l → D.Step i T l) :
    ∑ Q ∈ middle roots N 36, D.mass (readDay Q) 36 9 ∅ ≤ D.normalizer 36 9 - 1 := by
  have h := D.total_le readDay 36 9 _ ∅ [] runsOf_empty (separate roots N 36)
    (fun _ => hfirst) hsteps
  have he : readDay (N:=N) (fun _ => ∅) = fun _ => ∅ := by funext t; simp [readDay]
  have hne : (fun _ => ∅) ∉ middle roots N 36 := by
    intro hm
    exact (mem_erase.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).1).1 rfl
  rw [sum_insert hne, he, empty_mass, potential, slicePot_empty, mul_one] at h
  linarith

#print axioms middle_le
end Chain
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
