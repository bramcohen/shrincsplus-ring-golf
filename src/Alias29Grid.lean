import Alias29Average
namespace Short2755.Primary.RootGame.Alias29.Load
open Windows Distinct Census Finset RateAudit _root_.Alias29
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
structure Grid (B : Type) [Fintype B] where
  dist : Fin 3 → Fin 28 → Law B
  cell : Fin 3 → Fin 28 → B → Block
namespace Grid
variable {B X I K : Type} [Fintype B] [Fintype X] [DecidableEq X] [Fintype I] [Fintype K]
variable (d : Grid B)
def test (g : ℚ → ℚ) (t : Fin 3) (j : ℕ) : ℚ :=
  if h : 0 < j ∧ j ≤ 28 then
    let i : Fin 28 := ⟨j-1, by omega⟩
    (d.dist t i).ev fun b => (d.cell t i b).value g
  else 0

theorem positive (p : Block) (i : p.I) : 0 ≤ p.pre.amount p.extra i :=
  add_nonneg (p.extraPos i) (sum_nonneg fun j _ => mul_nonneg (p.pre.pos j) (p.pre.obs j i))
theorem good (g : ℚ → ℚ) (hg : ∀ v, 0 ≤ v → 0 ≤ g v) (t : Fin 3) : Good (d.test g t) := by
  constructor
  · intro j
    unfold test
    split
    · exact sum_nonneg fun b _ => mul_nonneg (Law.pos _ b)
        (sum_nonneg fun i _ => mul_nonneg (Law.pos _ i) (hg _ (positive _ i)))
    · exact le_rfl
  · intro j hj
    exact dif_neg (by omega)
variable (w : Row) (ν : Law K) (m : K → Mask X) (μ : Law I) (x : S0 X → I → ℚ)
def Marginal := ∀ g : ℚ → ℚ, g 0 = 0 → (∀ v, 0 ≤ v → 0 ≤ g v) →
  ∀ j, μ.ev (fun i => g (x j i)) = ν.ev fun k => roll (m k).law
    (fun u => masked tier (fun z => (m z).allowed) (d.test g) k j (u j)) (2^40+w.cap) (fun _ => 0)

def mixture (hw : w ∈ tightTable) (h : d.Marginal w ν m μ x) :
    Mixture μ x (Fin 3 × Fin 28 × B) where
  b u := d.cell u.1 u.2.1 u.2.2
  rate u := price w u.1 u.2.1 * (d.dist u.1 u.2.1).wt u.2.2
  pos _ := mul_nonneg (pricePos ..) (Law.pos ..)
  covers := by
    intro g h0 hp
    refine (average w hw ν m μ (fun j i => g (x j i)) (d.test g)
      (d.good g hp) (fun t => dif_neg (by omega)) (h g h0 hp)).trans_eq ?_
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => ?_
    have hi : 0 < i.val+1 ∧ i.val+1 ≤ 28 := by omega
    simp only [test,dif_pos hi,Nat.add_sub_cancel, Fin.eta,Law.ev,mul_sum,mul_assoc]

#print axioms mixture
end Grid
end
end Short2755.Primary.RootGame.Alias29.Load
