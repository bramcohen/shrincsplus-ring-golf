import TrioColumns
import TrioBudget
namespace Short2755.Primary.Trio
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

variable (i : Fin 31) (B : Fin (load i) → Path) (p : Phys) (R : Matrix (load i))
def pick (s : Index) (w : Column i) : Option Knot :=
  if h : cuts i B (fun _ => w) p s ≠ 0 then
    some (bracket (rankSmall i B (fun _ => w) p s h) (limits i B (fun _ => w) p s).2)
  else none
def terminal (j : ℕ) :=
  let n := occupancy i B (dest i p)
  best (Cert.exactMean n) (rho^j * (base i*RootSize.second n))
def dp := avg (pick i B p) (terminal i B p) slots 0

theorem green (h : Alive i B R p) (l : List Index) (j : ℕ) :
    fixed (pick i B p) (terminal i B p) R l j =
      grid (Cert.exactMean (number i B R p)) (base i * RootSize.second (number i B R p))
        (l.map (fun s => bracket (rankSmall i B R p s (h s)) (limits i B R p s).2)) j := by
  induction l generalizing j with
  | nil =>
    rw [fixed,terminal,List.map_nil,grid,number,stable]
  | cons s l ih =>
    have e : pick i B p s (R s) =
        some (bracket (rankSmall i B R p s (h s)) (limits i B R p s).2) := by
      unfold pick
      rw [dif_pos (show cuts i B (fun _ => R s) p s ≠ 0 from h s)]
      rfl
    rw [fixed,e,List.map_cons,grid]
    simp only [action,ih]
theorem red (s : Index) (h : cuts i B R p s = 0) (l : List Index) (hs : s ∈ l) (j : ℕ) :
    fixed (pick i B p) (terminal i B p) R l j = 0 := by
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
    payment i B R p = fixed (pick i B p) (terminal i B p) R slots 0 := by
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
theorem remaining {a b : ℕ} :
    transfer i a b ↔ ∀ x, umean (Fin (load i) → Path) (fun v => dp i v x) ≤
      envelope (scaledOut a) (scaledOut b) x := by
  unfold transfer
  simp_rw [exactDP]
#print axioms exactDP
#print axioms remaining
end
end Short2755.Primary.Trio
