import Alias29ExternalCompare
import WeakTilt
namespace Short2755.Primary.RootGame.Alias29.External.Wide
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.CodeW
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch Distinct
open _root_.Alias29 (rawMass)
open CellChoice.Build.Weak (ratio ratioOne tailBound changeRate)
open CellChoice.Build
open _root_.Short2755.Primary.Grid.Join.Measure

def size (s : Finset Place) := ∑ j : Place, if j ∈ s then rawMass j else 0
structure SetData where
  s : Finset Place
  lower : 29 * Second.Zw ≤ size s

def ofFailures (a : CellChoice.Build.KeyTail.Failures) (h : CellChoice.Build.KeyTail.usable a) :
    SetData where
  s := Census.keep a.leaf a.branch a.suffix a.top
  lower := by
    have e := _root_.Alias29.usable a.leaf a.branch a.suffix a.top (Fintype.card_fin 512)
      h.1 h.2.1 h.2.2.1 h.2.2.2
    rw [_root_.Alias29.live_eq] at e
    simp only [size,Census.keep,mem_filter,mem_univ,true_and,ite_not]
    exact e

variable (a : SetData)
theorem limits : 29 * (Second.Zw:ℚ) ≤ (size a.s:ℚ) ∧ (size a.s:ℚ) ≤ 29*(Z:ℚ) := by
  refine ⟨by exact_mod_cast a.lower,?_⟩
  have b : size a.s ≤ 29 * Z := by
    refine le_trans (b:=∑ j : Place, rawMass j) (sum_le_sum fun i _ => ?_) ?_
    · split <;> omega
    · rw [_root_.Alias29.raw_total,Fintype.card_fin]
      decide +kernel
  exact_mod_cast b

theorem sizePos : 0 < (size a.s:ℚ) := lt_of_lt_of_le (by decide +kernel) (limits a).1
def law : Law Place where
  wt j := ((if j ∈ a.s then rawMass j else 0:ℕ):ℚ)/size a.s
  pos j := div_nonneg (Nat.cast_nonneg _) (sizePos a).le
  unit := by
    rw [←sum_div,←Nat.cast_sum]
    exact div_self (sizePos a).ne'

theorem rate0 (j : Place) :
    Search.bare.law.wt j = (rawMass j:ℚ)/(29*(Z:ℚ)) := by
  change (Search.bare.ticket j:ℚ)/Search.bare.mass = _
  rw [Census.Mask.ticket,if_pos (Search.anyPlace j),Search.bare_total]
  congr 1
  decide +kernel

theorem weights (j : Place) (mem : j ∈ a.s) :
    0 ≤ Search.bare.law.wt j ∧ Search.bare.law.wt j ≤ (law a).wt j ∧
    (law a).wt j ≤ 36/Second.Zw ∧ (law a).wt j ≤ ratio*Search.bare.law.wt j := by
  obtain ⟨lo,hi⟩ := limits a
  have m := sizePos a
  have lim : (rawMass j:ℚ) ≤ 29*36 := by exact_mod_cast _root_.Alias29.single_bound j.2.1 j.2.2.2
  rw [rate0,show (law a).wt j = (rawMass j:ℚ)/size a.s from by exact congrArg (fun n : ℕ => (n:ℚ)/size a.s) (if_pos mem)]
  have pos : 0 ≤ (rawMass j:ℚ) := Nat.cast_nonneg _
  refine ⟨div_nonneg pos (by decide +kernel),div_le_div_of_nonneg_left pos m hi,
    (div_le_div_of_nonneg_right lim m.le).trans ((div_le_div_of_nonneg_left
      (by norm_num) (by decide +kernel) lo).trans (by decide +kernel)),?_⟩
  refine (div_le_div_of_nonneg_left pos (by decide +kernel) lo).trans_eq ?_
  unfold ratio
  have hz : (Z:ℚ) ≠ 0 := by decide +kernel
  field_simp

theorem valid (k : Fin 3) (n : ℕ) : 0 ≤ full k n ∧ full k n ≤ 1 :=
  ⟨full_nn _ _, Event.capMean fun _ => Event.capMean fun _ => by split <;> norm_num⟩
def mean (n : ℕ) := (law a).ev fun j =>
  single ((law a).wt j) (full (Census.tier j)) n 0
theorem compare (u : Key) (clean : u.m = Search.bare) (n : ℕ) (hn : n ≤ 2^40+71761947897) :
    mean a n ≤ ratio^94 * average u n + Weak.tail := by
  have rp : 0 ≤ ratio := le_trans zero_le_one ratioOne
  have tt : 0 ≤ Weak.tail := by unfold Weak.tail; positivity
  have e : (∑ j, (law a).wt j * Weak.tail) = Weak.tail := by rw [←sum_mul,(law a).unit,one_mul]
  unfold mean average Law.ev
  rw [clean]
  conv_rhs => rhs; rw [←e]
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  let p := (law a).wt j
  let t := (Search.bare.law).wt j
  have nn := (Weak.unit _ (valid (Census.tier j)) (Search.bare.law.pos j)
    (show t ≤ 1 by
      unfold t
      rw [rate0]
      have lim : (rawMass j:ℚ) ≤ 29*36 := by exact_mod_cast _root_.Alias29.single_bound j.2.1 j.2.2.2
      exact (div_le_div_of_nonneg_right lim (by decide +kernel : 0 ≤ 29 * (Z:ℚ))).trans (by decide +kernel)) n 0).1
  by_cases mem : j ∈ a.s
  · obtain ⟨ht,le,pu,b⟩ := weights a j mem
    have hp := ht.trans le
    have u := pu.trans (by decide +kernel : (36:ℚ)/Second.Zw ≤ 1)
    have main := (changeRate _ (valid (Census.tier j)) ht le u b n 0 94).trans
      (add_le_add le_rfl (tailBound hn hp pu))
    refine (mul_le_mul_of_nonneg_left main hp).trans ?_
    rw [mul_add]
    apply add_le_add _ le_rfl
    apply (mul_le_mul_of_nonneg_right b (mul_nonneg (pow_nonneg rp _) nn)).trans_eq
    change ratio*t*(ratio^93 * single t (full (Census.tier j)) n 0) =
      ratio^94*(t * single t (full (Census.tier j)) n 0)
    ring
  · have z : (law a).wt j = 0 := by
      change ((if j ∈ a.s then rawMass j else 0:ℕ):ℚ)/size a.s = _
      rw [if_neg mem,Nat.cast_zero,zero_div]
    rw [z,zero_mul,zero_mul,add_zero]
    exact mul_nonneg (pow_nonneg rp _) (mul_nonneg ((Search.bare.law).pos j) nn)
#print axioms Wide.compare
end
end Short2755.Primary.RootGame.Alias29.External.Wide

-- rss41004
