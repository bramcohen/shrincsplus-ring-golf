import TrioEarlyGroup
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
variable {q : ℕ} (D : Finset (Fin q)) (p : Fin q → ℕ) (c : Fin q)
def free := (insert c D)ᶜ
def origins (x : Batch q) (j : Fin q) := front (free D c) (fun a => p a/2048) j (x j)
def seeds (x : Batch q) (j : Fin q) := if j ∈ free D c then (x j).val else p j
def fixedStarts (z : ℕ) := D.filter fun j => startCan z (p j/2048)
def fixedEnds (z : ℕ) := D.filter fun j => z ∈ endSet (p j)
def activeStarts (x : Batch q) (z : ℕ) := (free D c).filter fun j =>
    lMain z (origins D p c x j) ∨ potential (front (free D c) (fun a => p a/2048)) (lAlt z) lNext j x
def poolStarts (x : Batch q) (z : ℕ) := activeStarts D p c x z ∪ (if c ∈ D then ∅ else {c})
def starts (x : Batch q) (z : ℕ) := fixedStarts D p z ∪ poolStarts D p c x z
def self (D : Finset (Fin q)) (c : Fin q) : ℚ := if c ∈ D then 0 else 1
theorem freshMem (j : Fin q) : j ∈ free D c ↔ j≠c ∧ j∉D := by simp [free]
theorem poolSize (x : Batch q) (z : ℕ) :
    ((poolStarts D p c x z).card:ℚ) =
      self D c + pooled (free D c) (leftPool (free D c) (fun a => p a/2048) z) x := by
  have dis : Disjoint (activeStarts D p c x z) (if c ∈ D then ∅ else {c}) := by
    apply disjoint_left.mpr
    intro j hj hk
    have ne := ((freshMem D c j).mp (mem_filter.mp hj).1).1
    split at hk <;> simp [ne] at hk
  unfold poolStarts
  rw [card_union_of_disjoint dis,Nat.cast_add,add_comm]
  congr 1
  · unfold self
    split <;> simp
  unfold activeStarts pooled
  rw [←sum_boole]
  apply sum_congr rfl
  intro j hj
  let u := origins D p c x j
  let alt := potential (front (free D c) (fun a => p a/2048)) (lAlt z) lNext j x
  have ex (a : lMain z u) (b : alt) : False := by
    have lt : u<2048 := by simp [u,origins,front,hj]
    exact leftExclusive z u lt a b.1
  change (if lMain z u ∨ alt then (1:ℚ) else 0) = flag (lMain z u)+flag alt
  by_cases a : lMain z u <;> by_cases b : alt <;> first | exact False.elim (ex a b) | simp [flag,a,b]
theorem startSize (x : Batch q) (z : ℕ) :
    (starts D p c x z).card = (fixedStarts D p z).card+(poolStarts D p c x z).card := by
  apply card_union_of_disjoint
  apply disjoint_left.mpr
  intro j hj h
  have f := (mem_filter.mp hj).1
  rcases mem_union.mp h with h|h
  · exact ((freshMem D c j).mp (mem_filter.mp h).1).2 f
  split at h
  · simp at h
  · exact (by assumption : c∉D) (mem_singleton.mp h ▸ f)
theorem which (x : Batch q) (z : ℕ) (j) (hj : j ∈ starts D p c x z) :
    j ∉ D ↔ j ∈ poolStarts D p c x z := by
  constructor
  · intro n
    exact (mem_union.mp hj).resolve_left fun a => n (mem_filter.mp a).1
  intro e n
  rcases mem_union.mp e with h|h
  · exact ((freshMem D c j).mp (mem_filter.mp h).1).2 n
  split at h
  · simp at h
  exact (by assumption : c∉D) (mem_singleton.mp h ▸ n)

theorem admitBatch (x : Batch q) (z n : ℕ) (hn : n<4194304) (j : Fin q)
    (a : supplies (n/2048) (origins D p c x j))
    (hz : flippedEnd (n/64)=z) (hs : ∃ k, close (n/2048) (origins D p c x k))
    (small : origins D p c x j<2048) :
    j ∈ starts D p c x z := by
  let u := origins D p c x j
  have eq : (2048*u+n%2048)/2048=u := by omega
  have h : supplies (n/2048) u := a
  have same : n/4096=u/2 := by
    have w := assignedHalf n (2048*u+n%2048) hn (by unfold u; omega) (by unfold assigned; rw [eq]; exact a)
    rw [w,←show 2048*2=4096 by decide,←Nat.div_div_eq_div_mul,eq]
  by_cases he : j∈D
  · apply mem_union_left
    have t := (midHit z n u same hz).2
    have e : u=p j/2048 := by simp [u,origins,front,free,he]
    rw [e] at t
    exact mem_filter.mpr ⟨he,t⟩
  apply mem_union_right
  by_cases hc : j=c
  · subst j
    exact mem_union_right _ (by simp [he])
  apply mem_union_left
  refine mem_filter.mpr ⟨(freshMem D c j).mpr ⟨hc,he⟩,?_⟩
  have x7 : n/2048 ∈ leftSet z := by
    have ht := startMem (n/64)
    rw [Nat.div_div_eq_div_mul,hz,Nat.mod_eq_of_lt (by omega)] at ht
    exact ht
  by_cases h0 : n/2048=u
  · exact Or.inl (h0 ▸ x7 : u ∈ leftSet z)
  have alt : n/2048=toss u := by
    have eq := same
    unfold toss
    omega
  obtain ⟨k,hk⟩ := hs
  have ne : n/2048%2049≠u%2049 := by unfold u at *; omega
  have neq := (witnessNear _ _ _ h ne hk).1
  rw [alt] at hk x7
  exact Or.inr ⟨x7,k,fun e => neq (by rw [e]),hk⟩
#print axioms poolSize
#print axioms admitBatch
end Early
end Window
end
end Short2755.Primary.TrioCross
