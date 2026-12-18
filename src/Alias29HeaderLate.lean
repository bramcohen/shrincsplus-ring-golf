import Alias29HeaderRuns
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace Alias29.Header
open Finset
variable {q : ℕ} {s : Stream q}
attribute [local irreducible] alive hit

/-- Occupying a depth-4 interior key also excludes every depth-10 key. -/
theorem exclude10 (t : Tracks s) {i : Fin q} {c : ℕ} (hc : 0 < c) (hc' : c < 16)
    (he : key s 4 c = (t.p i 4).val) : i ∉ hit t 10 := by
  open Short2755.Primary.RootGame.Alias29.Geometry in
    have h := hitReach t (n:=6) he
    intro h10
    obtain ⟨b,hb,e⟩ := (hit_iff t 10 i).mp h10
    obtain ⟨z,low,high,es⟩ := lift (n:=5) h
    change 2*32*(c:ℤ)-32 ≤ z at low
    change z < 2*32*(c:ℤ)+32 at high
    exact altExclusion (a:=0) (b:=1024) es (by omega) (by omega)
      ⟨b,by omega,by omega,relative t e⟩

def pool (s : Stream q) (n : ℕ) := expandAt (alive s 5) n
def keys10 (s : Stream q) := pool s 5 ∪ shift (pool s 5)
theorem count10 (s : Stream q) : (keys10 s).card ≤ 33*(alive s 5).card := by
  have h := card_union_add_card_inter (pool s 5) (shift (pool s 5))
  rw [shift_card] at h
  have e := expansion (alive s 5) 5
  have p := inside_card (pool s 5)
  have hh := inside_card (alive s 5)
  unfold inside at *
  unfold keys10 pool at *
  omega

theorem pool_mem {i n : ℕ} (h : i ∈ pool s n) :
    i / 2^n ∈ alive s 5 ∧ i < 32*2^n := by
  unfold pool at h
  induction n generalizing i with
  | zero =>
    rw [expandAt] at h
    simpa using And.intro h (show i < 32 from size s h)
  | succ n ih =>
    rw [expandAt,children_mem] at h
    obtain ⟨ha,hb⟩ := ih h
    rw [Nat.pow_succ, Nat.mul_comm _ 2, ← Nat.div_div_eq_div_mul]
    exact ⟨ha,by omega⟩

def points (s : Stream q) (n u : ℕ) :=
  (pool s n).filter (fun i => site s (5+n) i = u)

theorem total_points (s : Stream q) (n : ℕ) :
    (∑ u ∈ range 2049, (points s n u).card) = (alive s 5).card * 2^n := by
  have e : (range 2049).biUnion (points s n) = pool s n := by
    ext i
    rw [mem_biUnion]
    exact ⟨fun ⟨_,_,h⟩ => (mem_filter.mp h).1,
      fun h => ⟨_,mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 2049)),mem_filter.mpr ⟨h,rfl⟩⟩⟩
  have hd : (range 2049 : Set ℕ).PairwiseDisjoint (points s n) := by
    intro x _ y _ ne
    exact disjoint_left.mpr (fun _ hx hy => ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
  rw [← card_biUnion hd, e]
  exact (expansion _ _).1

theorem point_bound (s : Stream q) {n : ℕ} (hn : n ≤ 11) (u : ℕ) :
    (points s n u).card ≤ (alive s 5).card := by
  apply card_le_card_of_injOn (fun i => i / 2^n)
  · exact fun _ h => (pool_mem (mem_filter.mp h).1).1
  · intro i hi j hj e
    have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have h1 := Nat.mod_lt i (show 0 < 2^n from Nat.pow_pos (by decide))
    have h2 := Nat.mod_lt j (show 0 < 2^n from Nat.pow_pos (by decide))
    have h3 := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    have h4 := Nat.mod_add_div i (2^n)
    have h5 := Nat.mod_add_div j (2^n)
    dsimp only at e
    rw [e] at h4
    unfold site at he
    omega

theorem overall_bound (s : Stream q) (a u : ℕ) :
    (points s (6+a) u).card ≤ 2^a := by
  refine le_trans (b:=(range (2^a)).card) ?_ (card_range _).le
  apply card_le_card_of_injOn (fun i => i/2048)
  · intro i h
    have ht := (pool_mem (mem_filter.mp h).1).2
    rw [Nat.pow_add, ← Nat.mul_assoc] at ht
    exact mem_range.mpr (by dsimp; omega)
  · intro i hi j hj e
    exact distinct s _ e ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
end Alias29.Header
