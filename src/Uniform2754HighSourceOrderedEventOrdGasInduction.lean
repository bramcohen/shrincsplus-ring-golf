import Uniform2754HighSourceOrderedEventOrdLineWireK3
import Uniform2754HighSourceOrderedEventOrdGasPos

/-! Backward induction for weighted slice histories. The edge ending at t
uses the data indexed by t. Its source is the slice at t-1. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
namespace RunChain
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

abbrev Slice := Finset Site

structure Schedule where
  lam : ℝ
  xi : ℝ
  kap : ℕ → ℝ
  region : ℕ → Finset (ZMod 2049)
  w : ℕ → ℝ
  B : ℕ → ℝ
  orph : ℕ → Site → ℝ
  rootKid : ℕ → Slice
  hlam : 1 ≤ lam
  hxi : 1 ≤ xi
  hkap : ∀ t, 0 ≤ kap t
  hw : ∀ t, 0 ≤ w t
  hB : ∀ t, 0 ≤ B t
  horph : ∀ t x, 0 ≤ orph t x

namespace Schedule
variable (D : Schedule)

def potential (s : ℕ) (S : Slice) (l : List ℕ) :=
  slicePot D.lam (D.kap s) D.xi S (D.region s) l

def activity (t : ℕ) (S : Slice) := siteAct (D.kap t) (D.B t) (D.orph t) (D.rootKid t) S

def gamma (t : ℕ) := gasGam (D.lam * D.w t) D.xi (D.kap t) (D.B t)
  (D.orph t) (D.rootKid t) (D.region t) nxtRS

def Step (s : ℕ) := SliceStep D.lam (D.kap s) (D.kap (s+1)) D.xi (D.lam * D.w (s+1))
  (D.B (s+1)) (D.region s) (D.region (s+1)) (D.orph (s+1)) (D.rootKid (s+1)) curRS nxtRS

def edge (t : ℕ) (S T : Slice) : ℝ :=
  match nxtRS T with
  | none => 0
  | some l => D.w t ^ l.length *
      ∏ x ∈ T, siteAct 1 (D.B t) (D.orph t) (D.rootKid t) S x

theorem edge_empty (t : ℕ) (S : Slice) : D.edge t S ∅ = 1 := by
  simp [edge,nxtRS_empty]

theorem edge_nonneg (t : ℕ) (S T : Slice) : 0 ≤ D.edge t S T := by
  unfold edge
  cases nxtRS T with
  | none => exact le_rfl
  | some l =>
    exact mul_nonneg (pow_nonneg (D.hw _) _) (prod_nonneg fun x _ =>
      siteAct_nonneg zero_le_one (D.hB t) (D.horph t) _ _ x)

theorem gamma_one (t : ℕ) : 1 ≤ D.gamma t :=
  gasGam_ge_one (mul_nonneg (zero_le_one.trans D.hlam) (D.hw _)) D.hxi (D.hkap _)
    (D.hB _) (D.horph _) _ _ _ nxtRS_empty

theorem edge_potential (t : ℕ) (S T : Slice) {l : List ℕ} (h : nxtRS T = some l) :
    D.edge t S T * D.potential t T l =
      gasWt (D.lam * D.w t) D.xi (D.activity t S) (D.region t) T l := by
  have hl := (nxtRS_eq_some.mp h).1
  have hf : ¬ IsFull T := by intro hf; rw [runsOf_of_full hf] at hl; contradiction
  have ha : D.activity t S = fun x =>
      D.kap t * siteAct 1 (D.B t) (D.orph t) (D.rootKid t) S x := by
    funext x
    unfold activity siteAct
    split_ifs <;> ring
  unfold edge potential slicePot gasWt
  rw [h, listPot_eq_pow, runsOf_sum hf hl, ha, prod_mul_distrib, prod_const, mul_pow]
  dsimp only
  ring

def mass (path : ℕ → Slice) : ℕ → ℕ → Slice → ℝ
  | 0, _, _ => 1
  | n+1, s, S => D.edge (s+1) S (path (s+1)) * mass path n (s+1) (path (s+1))

def normalizer (n s : ℕ) := ∏ i ∈ range n, D.gamma (s+i+1)

theorem normalizer_succ (n s : ℕ) :
    D.normalizer (n+1) s = D.gamma (s+1) * D.normalizer n (s+1) := by
  unfold normalizer
  rw [prod_range_succ', mul_comm]
  simp only [Nat.add_zero, Nat.add_right_comm s 1, Nat.add_assoc]

theorem normalizer_nonneg (n s : ℕ) : 0 ≤ D.normalizer n s :=
  prod_nonneg fun _ _ => zero_le_one.trans (D.gamma_one _)

theorem terminal {s : ℕ} (hk : 1 ≤ D.kap s) (S : Slice) (l : List ℕ) :
    1 ≤ D.potential s S l := by
  unfold potential slicePot
  rw [listPot_eq_pow]
  exact one_le_mul_of_one_le_of_one_le (one_le_xiW D.hxi _ _)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ D.hlam) (one_le_pow₀ hk))

variable {ι : Type} (path : ι → ℕ → Slice)

/-- Histories need only be distinguished by the dates being summed. -/
def Separate (F : Finset ι) (n s : ℕ) : Prop :=
  ∀ i ∈ F, ∀ j ∈ F, (∀ t, s < t → t ≤ s+n → path i t = path j t) → i = j

theorem total_le (n s : ℕ) (F : Finset ι) (S : Slice) (l : List ℕ)
    (hs : runsOf S = some l) (hinj : Separate path F n s)
    (hk : 1 ≤ D.kap (s+n))
    (hfirst : 0 < n → gasZ (D.lam * D.w (s+1)) D.xi (D.activity (s+1) S)
      (D.region (s+1)) nxtRS ≤ D.gamma (s+1) * D.potential s S l)
    (hsteps : ∀ i, s < i → i < s+n → D.Step i) :
    ∑ i ∈ F, D.mass (path i) n s S ≤ D.normalizer n s * D.potential s S l := by
  induction n generalizing s F S l with
  | zero =>
    have hc : F.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
      hinj i hi j hj (fun t ht ht' => by omega)
    simp only [mass, sum_const, nsmul_eq_mul, mul_one, normalizer, range_zero, prod_empty, one_mul]
    exact le_trans (by exact_mod_cast hc : (F.card:ℝ) ≤ 1) (D.terminal hk S l)
  | succ n ih =>
    rw [← sum_fiberwise F (fun i => path i (s+1)), normalizer_succ]
    have hn := D.normalizer_nonneg n (s+1)
    refine le_trans ?_ (show gasZ (D.lam * D.w (s+1)) D.xi (D.activity (s+1) S)
        (D.region (s+1)) nxtRS * D.normalizer n (s+1) ≤ _ from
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
    | none => simp [edge, ht]
    | some l' =>
      have hin : Separate path G n (s+1) := by
        intro i hi j hj he
        obtain ⟨hi,ei⟩ := mem_filter.mp hi
        obtain ⟨hj,ej⟩ := mem_filter.mp hj
        apply hinj i hi j hj
        intro t hlo hhi
        by_cases e : t = s+1
        · rw [e,ei,ej]
        exact he t (by omega) (by omega)
      have hl := (nxtRS_eq_some.mp ht).1
      have hi := ih (s+1) G T l' hl hin (by rwa [show s+1+n=s+n.succ by omega])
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

theorem nonempty_le [DecidableEq ι] (n s : ℕ) (F : Finset ι) (e : ι)
    (he : path e = fun _ => ∅) (hne : e ∉ F)
    (hinj : Separate path (insert e F) n s)
    (hk : 1 ≤ D.kap (s+n)) (hsteps : ∀ i, s < i → i < s+n → D.Step i) :
    ∑ i ∈ F, D.mass (path i) n s ∅ ≤ D.normalizer n s - 1 := by
  have h := D.total_le path n s (insert e F) ∅ [] runsOf_empty hinj hk
    (fun _ => sliceStep_empty _ _ _ _ _ _ _ _ _ _ curRS nxtRS curRS_empty) hsteps
  rw [sum_insert hne, he, empty_mass, potential, slicePot_empty, mul_one] at h
  linarith

#print axioms total_le
#print axioms nonempty_le
end Schedule
end
end RunChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
