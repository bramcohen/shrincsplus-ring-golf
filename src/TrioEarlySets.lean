import TrioEarlySites
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Early
def band (a b : ℕ) := (range b).image fun n => (a+n)%2049
def leftSet (z : ℕ) := (range 32).image fun t => (1985*(z+2049-t))%2049
def rightSet (y : ℕ) := band (64*y) 64
def outer (y : ℕ) := band (64*y+2047) 68
def tri (v : ℕ) := ({v%2049,(v+1024)%2049,(v+1025)%2049}:Finset ℕ)
theorem triSize (v) : (tri v).card ≤ 3 := by
  unfold tri
  exact (card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)
theorem triMem (x y : ℕ) : close x y ↔ x%2049 ∈ tri y := by simp [close,tri]
theorem triSymm (x y : ℕ) (h : close x y) : close y x := by
  rcases h with h|h|h
  · exact .inl h.symm
  · exact .inr (.inr (by omega))
  exact .inr (.inl (by omega))
theorem triCount {A : Finset ℕ} {a b c : ℕ}
    (h : a ∈ A → b ∈ A → False) : (A ∩ {a,b,c}).card ≤ 2 := by
  by_cases ha : a ∈ A
  · have no := h ha
    have sub : A ∩ {a,b,c} ⊆ ({a,c}:Finset ℕ) := by
      intro x hx
      simp only [mem_inter,mem_insert,mem_singleton] at hx ⊢
      rcases hx.2 with e|e|e
      · exact Or.inl e
      · exact absurd (e ▸ hx.1) no
      exact Or.inr e
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  have sub : A ∩ {a,b,c} ⊆ ({b,c}:Finset ℕ) := by
    intro x hx
    simp only [mem_inter,mem_insert,mem_singleton] at hx ⊢
    rcases hx.2 with e|e
    · exact absurd (e ▸ hx.1) ha
    exact e
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
theorem rightTwo (y v : ℕ) : (rightSet y ∩ tri v).card ≤ 2 := by
  apply triCount
  intro ha hb
  obtain ⟨a,ha,ea⟩ := mem_image.mp ha
  obtain ⟨b,hb,eb⟩ := mem_image.mp hb
  simp only [mem_range] at ha hb
  omega
theorem leftFact (z t u : ℕ) (ht : t<32) (e : (1985*(z+2049-t))%2049 = u%2049) :
    (32*u+t)%2049=z%2049 := by
  rw [←Nat.mod_add_mod,←Nat.mul_mod_mod,←e,Nat.mul_mod_mod,←Nat.mul_assoc,Nat.mod_add_mod]
  omega
theorem leftTwo (z v : ℕ) : (leftSet z ∩ tri v).card ≤ 2 := by
  rw [show tri v = ({(v+1024)%2049,(v+1025)%2049,v%2049}:Finset ℕ) by
    ext; simp [tri]; tauto]
  apply triCount
  intro ha hb
  obtain ⟨a,ha,ea⟩ := mem_image.mp ha
  obtain ⟨b,hb,eb⟩ := mem_image.mp hb
  have fa := leftFact z _ _ (mem_range.mp ha) ea
  have fb := leftFact z _ _ (mem_range.mp hb) eb
  simp only [mem_range] at ha hb
  clear ea eb
  omega
theorem leftMem (x t : ℕ) (ht : t<32) : x%2049 ∈ leftSet ((32*x+t)%2049) := by
  refine mem_image.mpr ⟨t,mem_range.mpr ht,?_⟩
  have m : (32*x+t)%2049+2049-t = (32*x+t)%2049+(2049-t) := by omega
  rw [m,←Nat.mul_mod_mod, Nat.mod_add_mod,Nat.mul_mod_mod]
  omega
def toss (v : ℕ) := 2*(v/2)+(1-v%2)
theorem tossInj {u v : ℕ} (h : toss u=toss v) : u=v := by
  unfold toss at h
  omega
theorem startMem (x : ℕ) : x/32%2049 ∈ leftSet (flippedEnd x) := by
  let t := toss x
  have a : t/32=x/32 := by unfold t toss; omega
  change x/32%2049 ∈ leftSet (t%2049)
  have h := leftMem (x/32) (t%32) (Nat.mod_lt _ (by decide))
  rw [show 32*(x/32)+t%32=t by omega] at h
  exact h
theorem endMem (n : ℕ) : n%2049 ∈ rightSet (n/64) := by
  exact mem_image.mpr ⟨n%64,mem_range.mpr (by omega),by rw [Nat.div_add_mod]⟩
#print axioms startMem
#print axioms leftTwo
#print axioms rightTwo
end Early
end Window
end
end Short2755.Primary.TrioCross
