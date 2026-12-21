import Uniform2754CarrierShapeRow

/-! A terminal source fixes both summation indices. The price at one
shape then needs just the rank and one raw menu bucket. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierAccept
noncomputable section

def applicable (T : Table) (H k i b : ℕ) (w : Block) (r : Ranked) :=
  i ≤ r.a ∧ b ≤ H ∧ T (terminal i b) * 2^96 ≤ unscale H (r.seeds i) b ∧
    k = w.k ∧ r.a-k = w.fresh ∧ i = w.survivors

open scoped Classical in
def bucketMass (T : Table) (H k i b : ℕ) (w : Block) (r : Ranked) :=
  if applicable T H k i b w r then
    (r.weights i : ℚ) * bucket (_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a) w.marks w.early w.returns
  else 0

theorem terminal_path (T : Table) (H k i b : ℕ) (w : Block) (r : Ranked) (ws : List ℕ) :
    pathMass T H k (terminal i b) r ws (shapeOf w) =
      if i ≤ r.a ∧ b ≤ H ∧ T (terminal i b) * 2^96 ≤ unscale H (r.seeds i) b ∧
         k = w.k ∧ r.a-k = w.fresh ∧ i = w.survivors then
        (r.weights i : ℚ) * (if indices ws = (w.marks,w.early,w.returns)
          then ((ws.map fee).prod : ℚ) else 0)
      else 0 := by
  by_cases fits : i ≤ r.a ∧ b ≤ H
  · rw [pathMass,sum_eq_single_of_mem i (mem_range.mpr (by omega)),
      sum_eq_single_of_mem b (mem_range.mpr (by omega))]
    · simp [fits.1,fits.2,shapeOf,rawBlock,massOf,indices,ite_and,mul_ite]
    · intro y _ hy
      simp [terminal,Ne.symm hy]
    · intro x _ hx
      simp [terminal,Ne.symm hx]
  · rw [if_neg (by tauto),pathMass]
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
    have ne : terminal i b ≠ terminal x y := by
      have := mem_range.mp hx
      have := mem_range.mp hy
      simp only [terminal,ne_eq,Census.mk.injEq]
      omega
    simp [ne]

theorem terminal_mass (T : Table) (H k i b : ℕ) (w : Block) (rs : List Ranked) :
    rawMass T H k (terminal i b) rs (shapeOf w) =
      (rs.map (bucketMass T H k i b w)).sum := by
  unfold rawMass
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [terminal_path]
  unfold bucketMass applicable bucket
  induction _root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,Nat.cast_add]
    split <;> simp_all [mul_add]

/-- On a canonical supply only the listed row masses at live terminal
sources and contributing shapes need to be compared. -/
theorem supply_cap {n H k K j q : ℕ} {rs : List Ranked}
    (Φ : Supply) (T : Table) (nn : good T)
    (support : ∀ p ∈ Φ.source, T p ≠ 0 → ∃ i b, p = terminal i b)
    (shape : rs.all (shaped n k K) = true)
    (pay : ∀ i b, terminal i b ∈ Φ.source → T (terminal i b) ≠ 0 →
      ∀ row ∈ Φ.rows (terminal i b),
        lane true (unitOf row.1) (terminal i b) ⟨k,K-k,j,0,0⟩ ≠ 0 →
        rowMass (Φ.rows (terminal i b)) row.1 * 2^672 ≤
          (rs.map (bucketMass T H k i b (unitOf row.1))).sum)
    (paid : Ranked.amount H j rs ≤ ((H.factorial * 256^H * q : ℕ) : ℚ)) :
    roll (Φ.step 32) T ⟨k,K-k,j,0,0⟩ ≤ (q : ℚ) / 2^768 := by
  refine roll_of_mass (Φ.step 32) rfl T H j q shape nn ?_ paid
  intro p hp live w hw active
  have mem : p ∈ Φ.source := List.mem_toFinset.mp hp
  obtain ⟨i,b,rfl⟩ := support p mem live
  obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hw
  change menuMass ((Φ.rows (terminal i b)).map rowBlock) row.1 * 2^672 ≤
    rawMass T H k (terminal i b) rs (shapeOf (unitOf row.1))
  rw [rowBlockMass,terminal_mass]
  exact pay i b mem live row hrow active

#print axioms supply_cap
#print axioms terminal_mass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
