import Uniform2754ChainRepairGapSiteCap

/-! The reachable interval splits at most once at the residue boundary. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Grouped.Rank
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 1800000

def overlap (a n w : ℤ) : ℕ :=
  (min w (a+n)-a).toNat + (min w (a+n-2049)).toNat

theorem two_arcs (S : Finset ℤ) {a n w : ℤ} (ha : 0 ≤ a) (ua : a < 2049)
    (hw : w ≤ 2049)
    (hits : ∀ x ∈ S, 0 ≤ x ∧ x < w ∧ ∃ t, 0 ≤ t ∧ t < n ∧ Geometry.same (a+t) x) :
    S.card ≤ overlap a n w := by
  have sub : S ⊆ Ico a (min w (a+n)) ∪ Ico 0 (min w (a+n-2049)) := by
    intro x h
    obtain ⟨l,r,t,u,v,e⟩ := hits x h
    unfold Geometry.same at e
    rw [mem_union,mem_Ico,mem_Ico]
    omega
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  simp [Int.card_Ico,overlap]

def start (y x : ℤ) (j i : ℕ) :=
  (size (11+i-j)*(1024+x)-size i*y-1024)%2049

noncomputable def layer (a : Shape) (u : Spot) (i : ℕ) :=
  (Icc 0 (a.g*size i)).filter (fun x => canFollow a.y u.2 u.1 (i,x))

def count (y x g : ℤ) (j i : ℕ) :=
  overlap (start y x j i) (size (11+i-j)) (g*size i+1)

theorem layer_le (a : Shape) (u : Spot) {i : ℕ} (_h : i < u.1)
    (small : a.g*size i < 2049) :
    (layer a u i).card ≤ count a.y u.2 a.g u.1 i := by
  apply two_arcs _ (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
    (by omega)
  intro x hx
  obtain ⟨m,t,l,r,e⟩ := mem_filter.mp hx
  obtain ⟨lo,hi⟩ := mem_Icc.mp m
  refine ⟨lo,by omega,t,l,r,?_⟩
  change Geometry.same (size (11+i-u.1)*(1024+u.2)+t) (size i*a.y+(1024+x)) at e
  unfold Geometry.same at e ⊢
  omega

#print axioms layer_le
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Grouped.Rank
