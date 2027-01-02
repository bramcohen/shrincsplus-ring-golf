import Uniform2754ChainRimWarmShared
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
open Polynomial _root_.Uniform2754.ChainRimPack
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)
open Wide.History2754.Draws
noncomputable section
set_option exponentiation.threshold 65536
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000
section
/-- Polynomial-free coefficient expansion for the terminal fallback calculation. -/
def fusedCell (q : ℕ) (L I R J : ℕ → ℕ → ℕ) (F G : ℕ → ℕ → ℚ) (i : ℕ) :=
  ∑ d ∈ range (q+1), ∑ h ∈ range (d+1),
    ∑ e ∈ range (q+1), ∑ j ∈ range (e+1),
      if i = I d h + J e j then (F d h * L d h) * (G e j * R e j) else 0

theorem fusedEq (q : ℕ) (L I R J : ℕ → ℕ → ℕ) (F G : ℕ → ℕ → ℚ) (i : ℕ) :
    ((feature q L I F)*(feature q R J G)).coeff i = fusedCell q L I R J F G i := by
  simp only [feature, fusedCell, sum_mul]
  simp only [mul_sum, finsetSum_coeff]
  iterate 4
    apply sum_congr rfl
    intro a _
  rw [mul_mul_mul_comm, ← map_mul, ← pow_add,coeff_C_mul_X_pow]

theorem terminalCell (B : Raw) (q : ℕ) (d : Fin 4) (count lim : ℕ)
    (m w : Mask) (b : Region) (s r i : ℕ) :
    ((B.expand.P q d count m b r) * (B.expand.T q d lim w b s r)).coeff i =
      fusedCell q (leftWeight b r) (fun u j => (q+1)*u+(j-r))
        (rightWeight b s r) (fun e j => (q+1)*(e-s-r)+j)
        (B.F q d count m b.high) (B.G q (lateClass w lim) w b.high s) i :=
  fusedEq .. 

#print axioms terminalCell

theorem smallCell (B : Raw) {q : ℕ} (hq : q ≤ 12) (d : Fin 4) (count lim : ℕ)
    (m w : Mask) (b : Region) (s r i : ℕ) (hb : b ≠ .short) :
    ((B.expand.P q d count m b r) * (B.expand.T q d lim w b s r)).coeff i = 0 := by
  rw [terminalCell]
  unfold fusedCell
  iterate 4
    apply sum_eq_zero
    intro a ha
    rw [mem_range] at ha
  rename_i u hu h hh v hv
  cases b with
  | short => contradiction
  | early =>
    have e : ∀ d ≤ q, ∀ j, leftWeight .early r d j = 0 := by
      intro d hd j
      simp [leftWeight,Region.left,show ¬12<d by omega]
    simp [e u (by omega)]
  | late =>
    have e : ∀ u ≤ q, ∀ j, rightWeight .late s r u j = 0 := by
      intro u hu j
      simp [rightWeight,Region.right,show ¬12<u by omega]
    simp [e v (by omega)]

#print axioms smallCell

/-- For a small load there is only one nonzero region, and no cap on late activations. -/
theorem smallRough (B : Raw) {q : ℕ} (hq : q ≤ 12) (d : Fin 4)
    (count v n j : ℕ) (h : v+n ≤ 5) (m w : Mask) :
    rough B.expand q d count v n j m w =
      ∑ s ∈ range (count-v+1), ∑ r ∈ range (q+1),
        ∑ a ∈ range (q-(count+n)+1), ∑ y ∈ range (q+1),
          |fusedCell q (leftWeight .short r) (fun u k => (q+1)*u+(k-r))
            (rightWeight .short s r) (fun e k => (q+1)*(e-s-r)+k)
            (B.F q d count m false) (B.G q (lateClass w (v+n)) w false s) ((q+1)*a+y)| *
              PhysicalSum.ChainRim.broadCost s (count-v) (q-j) j (q-(count+n)) a y := by
  unfold rough
  simp only [if_pos h]
  rw [sum_eq_single_of_mem Region.short (by simp)]
  · simp only [terminalCell]
    rfl
  intro b _ hb
  simp only [smallCell B hq d count (v+n) m w b _ _ _ hb, abs_zero,zero_mul,sum_const_zero]
end

/-- Executable loop, with no classical finite-set eliminators. -/
def loop (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => loop f n + f n

theorem loopEq (f : ℕ → ℕ) (n : ℕ) : loop f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [loop]
  | succ n ih => rw [loop,ih,sum_range_succ]

def raiseTicket (q d x : ℕ) := x * (1024*precision)^(q-d)

theorem raiseEq {q d : ℕ} (hd : d ≤ q) (s x : ℕ) :
    (raiseTicket q d x : ℚ) / PhysicalSum.ChainRim.PackedRow.MenuDP.factor q s = (x : ℚ) / PhysicalSum.ChainRim.PackedRow.MenuDP.factor d s := by
  rw [div_eq_div_iff (factorOk q s).ne' (factorOk d s).ne']
  unfold raiseTicket PhysicalSum.ChainRim.PackedRow.MenuDP.factor
  push_cast
  rw [show (1024*(precision:ℚ))^q = (1024*(precision:ℚ))^(q-d)*(1024*(precision:ℚ))^d by
    rw [← pow_add,Nat.sub_add_cancel hd]]
  ring

/-- Integer convolution with a single common denominator per output column. -/
def integerCell (q : ℕ) (L I R J F G : ℕ → ℕ → ℕ) (i : ℕ) :=
  loop (fun d => loop (fun h => loop (fun e => loop (fun j =>
    if i = I d h + J e j then
      (raiseTicket q d (F d h) * L d h) * (raiseTicket q e (G e j) * R e j)
    else 0) (e+1)) (q+1)) (d+1)) (q+1)

theorem integerCellEq (q s : ℕ) (L I R J F G : ℕ → ℕ → ℕ) (i : ℕ) :
    fusedCell q L I R J (fun d h => (F d h : ℚ) / PhysicalSum.ChainRim.PackedRow.MenuDP.factor d 0)
      (fun e j => (G e j : ℚ) / PhysicalSum.ChainRim.PackedRow.MenuDP.factor e s) i =
      (integerCell q L I R J F G i : ℚ) / (PhysicalSum.ChainRim.PackedRow.MenuDP.factor q 0 * PhysicalSum.ChainRim.PackedRow.MenuDP.factor q s) := by
  simp only [fusedCell,integerCell,loopEq,Nat.cast_sum,Finset.sum_div]
  iterate 4
    apply sum_congr rfl
    intro a ha
    rw [mem_range] at ha
  rename_i d hd h hh e he
  split
  · push_cast
    rw [← raiseEq (show d ≤ q by omega),← raiseEq (show e ≤ q by omega)]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  simp

theorem sharedCell (q : ℕ) (d : Fin 4) (count lim : ℕ)
    (m w : Mask) (b : Region) (s r i : ℕ) :
    |((sharedRaw.expand.P q d count m b r) * (sharedRaw.expand.T q d lim w b s r)).coeff i| =
    (integerCell q (leftWeight b r) (fun u k => (q+1)*u+(k-r))
      (rightWeight b s r) (fun e k => (q+1)*(e-s-r)+k)
      (frontRow q d count m b.high) (backRow q (lateClass w lim) w b.high s) i : ℚ) /
      (PhysicalSum.ChainRim.PackedRow.MenuDP.factor q 0 * PhysicalSum.ChainRim.PackedRow.MenuDP.factor q s) := by
  rw [terminalCell]
  simp only [sharedRaw,integerCellEq]
  exact abs_of_nonneg (div_nonneg (by positivity) (mul_nonneg (factorOk ..).le (factorOk ..).le))
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
