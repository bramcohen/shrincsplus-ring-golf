import TrioGrid
namespace Short2755.Primary.Trio
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def slots : List (Fin 14) := [0,2,1,3,4,5,6,7,8,9,10,11,12,13]
theorem ordered : slots.Nodup ∧ slots.toFinset = univ := by decide +kernel

variable (i : Fin 31) (B : Fin (load i) → Path) (R : Matrix (load i)) (p : Phys)
def Alive := ∀ s, cuts i B R p s ≠ 0
def stages (h : Alive i B R p) : List Knot :=
  slots.map (fun s => bracket (rankSmall i B R p s (h s)) (limits i B R p s).2)

def base := ActiveCert.size i / 2^48
def payment :=
  if h : Alive i B R p then
    grid (Cert.exactMean (number i B R p)) (base i * RootSize.second (number i B R p))
      (stages i B R p h) 0
  else 0

theorem perPath :
    fee (number i B R p) (direct i B R p) ≤ base i * payment i B R p := by
  unfold payment
  split
  next h =>
    have e : direct i B R p = base i * ((stages i B R p h).map Knot.val).prod := by
      unfold direct stages
      simp only [List.map_map,Function.comp_def,bracketVal]
      rw [←List.prod_toFinset _ ordered.1,ordered.2]
      rfl
    rw [e]
    exact boundGrid _ _ (div_nonneg (ActiveCert.positive i) (by norm_num)) _
  next h =>
    unfold Alive at h
    push Not at h
    obtain ⟨s,hs⟩ := h
    have e : direct i B R p = 0 := by
      unfold direct
      rw [prod_eq_zero (mem_univ s) hs,mul_zero]
    rw [e]
    simp [fee,best,RootIndividual.charge]

theorem sumBound :
    diagCost i B R ≤ ActiveCert.size i * umean Phys (payment i B R) := by
  apply (sum_le_sum (s:=univ) (fun v _ => perPath i B R v)).trans
  rw [←mul_sum,umean,card,Nat.cast_pow,Nat.cast_ofNat,base]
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
#print axioms perPath
#print axioms targetFirst
end
end Short2755.Primary.Trio
