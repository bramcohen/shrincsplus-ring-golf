import Uniform2754ChainDetailed
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]

open Contacts

def start (k : ℕ) : Mix.State := ⟨k,0,0,0,0⟩
def root (K : Finset H) := fun j => kind 0 (Paired.rootGroup K j)
theorem atRoot (K : Finset H) : state (root K) = start K.card := by
  have hc : univ.filter (fun j => root K j = .center) = K := by
    ext j
    by_cases h : j ∈ K <;> simp [root, Paired.rootGroup,h,kind]
  have hz (c : Kind) (a : c ≠ .center) (d : c ≠ .free) :
      univ.filter (fun j => root K j = c) = ∅ := by
    ext j
    by_cases h : j ∈ K <;> simp [root,Paired.rootGroup,h,kind,Ne.symm a,Ne.symm d]
  simp only [state,End.asState,population,hc,hz .one (by decide) (by decide),
    hz .two (by decide) (by decide),hz .fresh (by decide) (by decide),hz .older (by decide) (by decide),
    card_empty,start]

def backup (q u k : ℕ) := Small.Packed.bound (Small.Packed.Series.bank q) u 0 k
def price (q u : ℕ) (D : Sparse) (p : Page) (j k : ℕ) :=
  if D 0 (start k) then min (p 0 (start k) j) (backup q u k) else backup q u k

theorem initial (u : ℕ) (D : Sparse) (p : Page) (j : ℕ) (K : Finset H) :
    book u D p 0 (root K) j = price (Fintype.card H) u D p j K.card := by
  have f : fallback u 0 (root K) j = backup (Fintype.card H) u K.card := by
    let g := fun s : Mix.State => backup (Fintype.card H) u s.k *
      Small.factor (111/100) s.x s.y s.h s.w
    change g (state (root K)) = _
    rw [atRoot]
    simp [g,start,Small.factor]
  simp only [book,blend,support,table,ChainGuard.withGuard,if_neg (by decide : 0 ≠ 11),f,atRoot,price]

def expectation (q u : ℕ) (v : ℕ → ℚ) :=
  (∑ k ∈ range (q+1), (q.choose k : ℚ) * (((u-1:ℕ):ℚ)^(q-k)*v k))/(u:ℚ)^q

theorem exactRate (u : ℕ) (D : Sparse) (p : Page) (j : ℕ) :
    ChainBins.rate (H:=H) u (book u D p) j = expectation (Fintype.card H) u
      (price (Fintype.card H) u D p j) := by
  rw [ChainBins.rate,ChainBins.binomial _ _ _ _ (initial u D p j)]
  rfl
#print axioms exactRate
end
end Uniform2754.ChainDetailed
