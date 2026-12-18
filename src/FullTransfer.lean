import FullGuard
import SevenMix
namespace Short2755.Primary.FullGuard
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
open Trio hiding fee payment perPath sumBound averageCost target targetFirst boundGrid dp green red same exactDP
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 12000

theorem boundGrid (n : ℕ) (z : ℚ) (hz : 0 ≤ z) (l : List Knot) :
    fee n (z * (l.map Knot.val).prod) ≤
      z * grid (Cert.exactMean n) (z*second n) l 0 := by
  have nn := meanNN n
  have ss : 0 ≤ second n := umean_nonneg fun _ => sq_nonneg _
  change Trio.cost (Cert.exactMean n) (second n) (z * (l.map Knot.val).prod) ≤ _
  rw [scaled nn ss (mul_nonneg hz (prodNN l))]
  apply le_trans _ (mul_le_mul_of_nonneg_left (enclose nn (mul_nonneg hz ss) l 0) hz)
  unfold Trio.norm
  rw [pow_zero,one_mul,mul_assoc,mul_assoc z, mul_left_comm z (l.map Knot.val).prod (second n)]

section
variable (i : Fin 31) (B : Fin (load i) → Path) (R : Matrix (load i)) (p : Phys)
def payment :=
  if h : Alive i B R p then
    grid (Cert.exactMean (number i B R p)) (Trio.base i * second (number i B R p))
      (stages i B R p h) 0
  else 0

theorem perPath :
    fee (number i B R p) (Trio.direct i B R p) ≤ Trio.base i * payment i B R p := by
  unfold payment
  split
  next h =>
    have e : Trio.direct i B R p = Trio.base i * ((stages i B R p h).map Knot.val).prod := by
      unfold Trio.direct stages
      simp only [List.map_map,Function.comp_def,bracketVal]
      rw [←List.prod_toFinset _ ordered.1,ordered.2]
      rfl
    rw [e]
    exact boundGrid _ _ (div_nonneg (ActiveCert.positive i) (by norm_num)) _
  next h =>
    unfold Alive at h
    push Not at h
    obtain ⟨s,hs⟩ := h
    have e : Trio.direct i B R p = 0 := by
      unfold Trio.direct
      rw [prod_eq_zero (mem_univ s) hs,mul_zero]
    rw [e]
    simp [fee,best,RootIndividual.charge]

theorem sumBound :
    diagCost i B R ≤ ActiveCert.size i * umean Phys (payment i B R) := by
  apply (sum_le_sum (s:=univ) (fun v _ => perPath i B R v)).trans
  rw [←mul_sum,umean,Trio.card,Nat.cast_pow,Nat.cast_ofNat,Trio.base]
  exact le_of_eq (by ring)
def averageCost := Cells.weight Windows.G i * umean (Fin (load i) → Path)
  (fun b => umean (Matrix (load i)) (diagCost i b))

def target (v : Phys) := umean (Fin (load i) → Path)
  (fun b => umean (Matrix (load i)) (fun r => payment i b r v))

theorem targetFirst :
    averageCost i ≤ Cells.weight Windows.G i * ActiveCert.size i * umean Phys (target i) := by
  rw [averageCost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
  apply (umean_mono (fun b => umean_mono (fun r => sumBound i b r))).trans
  simp_rw [umean_mul_left]
  have e (b : Fin (load i) → Path) := commute (payment i b)
  simp_rw [e]
  rw [commute (fun b v => umean (Matrix (load i)) (fun r => payment i b r v))]
  exact le_rfl

end
section
variable (i : Fin 31) (B : Fin (load i) → Path) (p : Phys) (R : Matrix (load i))
def finalFee (j : ℕ) :=
  let n := occupancy i B (dest i p)
  best (Cert.exactMean n) (rho^j * (Trio.base i*second n))
def dp := avg (pick i B p) (finalFee i B p) slots 0

theorem green (h : Alive i B R p) (l : List Index) (j : ℕ) :
    fixed (pick i B p) (finalFee i B p) R l j =
      grid (Cert.exactMean (number i B R p)) (Trio.base i * second (number i B R p))
        (l.map (fun s => bracket (rankSmall i B R p s (h s)) (limits i B R p s).2)) j := by
  induction l generalizing j with
  | nil =>
    rw [fixed,finalFee,List.map_nil,grid,number,stable]
  | cons s l ih =>
    have e : pick i B p s (R s) =
        some (bracket (rankSmall i B R p s (h s)) (limits i B R p s).2) := by
      unfold pick
      rw [dif_pos (show cuts i B (fun _ => R s) p s ≠ 0 from h s)]
      rfl
    rw [fixed,e,List.map_cons,grid]
    simp only [action,ih]
theorem red (s : Index) (h : cuts i B R p s = 0) (l : List Index) (hs : s ∈ l) (j : ℕ) :
    fixed (pick i B p) (finalFee i B p) R l j = 0 := by
  induction l generalizing j with
  | nil => simp at hs
  | cons t l ih =>
    rw [fixed]
    rcases List.mem_cons.mp hs with e|e
    · subst t
      have d : pick i B p s (R s) = none := by
        unfold pick
        rw [dif_neg (show ¬cuts i B (fun _ => R s) p s ≠ 0 from not_not.mpr h)]
      rw [d]; rfl
    · cases pick i B p t (R t) <;> simp only [action,ih e,mul_zero,add_zero]
theorem same :
    payment i B R p = fixed (pick i B p) (finalFee i B p) R slots 0 := by
  unfold payment
  split
  next h => exact (green i B p R h slots 0).symm
  next h =>
    unfold Alive at h
    push Not at h
    obtain ⟨s,hs⟩ := h
    exact (red i B p R s hs slots (by
      rw [←List.mem_toFinset,ordered.2]; exact mem_univ _) 0).symm
theorem exactDP :
    target i p = umean (Fin (load i) → Path) (fun b => dp i b p) := by
  apply umean_congr
  intro b
  simp_rw [same]
  exact columnDP _ _ _ ordered.1 _

end
open Trio.Joint
def row (i : Fin 31) (p : Phys) := umean (Fin (load i) → Path) (fun B => dp i B p)
theorem transferBound (i : Fin 31) {a b c : ℚ} (ha : 0 ≤ a) (hac : a ≤ c) (hb : 0 ≤ b)
    (wrap : ∀ p, exceptional p → row i p ≤ b)
    (eight : ∀ p, ¬ exceptional p → internal p → row i p ≤ c)
    (seven : ∀ p, ¬ exceptional p → ¬ internal p → row i p ≤ a) :
    TrioCross.amount i (diagCost i) ≤ Cells.weight Windows.G i * ActiveCert.size i *
      ((2034/2048)*(a+3/2048*b) + (14/2048)*(c+3/2048*b)) := by
  change averageCost i ≤ _
  apply (targetFirst i).trans
  rw [show target i = row i by funext v; exact exactDP i v]
  exact mul_le_mul_of_nonneg_left (mixedMean ha hac hb _ wrap eight seven)
    (mul_nonneg (Cells.nonneg _ _) (ActiveCert.positive i))
#print axioms transferBound
end
end Short2755.Primary.FullGuard
