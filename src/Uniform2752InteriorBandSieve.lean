import Uniform2752InteriorBandTriples
import Uniform2752InteriorBandDates
import Uniform2752InteriorFoldSieveCells

/-! Extract the large markers on a tape and bound the remaining gap
demand. A gap cell blocked at depth nine must use age six or later. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Type} {p : Tapes H} {f : FrameOf} {t : ℕ}

def pool (f : FrameOf) (p : Tapes H) (t : ℕ) :=
  arcs.filter fun x => ∃ l, f.marker p t x.1.val x.2.val l

theorem zero_pair {c : Bool} {x : Site} (h : f.atSite 0 x (1024 + (c.toNat : ℤ))) :
    Pair x (step f.site (f.turnBit c)) := by
  have e : step x (!(f.turnBit c)) = step f.site (f.turnBit c) := by
    apply Fin.ext
    cases r : f.reverse <;> cases c <;>
      simp [FrameOf.turnBit,FrameOf.atSite,Geometry.orient,Geometry.size,Geometry.same,r,step] at h ⊢ <;>
      omega
  rw [← e]
  exact pairStep _ _

theorem single_zero {w : Path} {j : ℕ} (site : f.site = Sibling w j)
    (miss : ¬ Immediate p w j) : SingleZero (pool f p (j+1)) := by
  have ends : ¬ ((0,0) ∈ pool f p (j+1) ∧ (0,1) ∈ pool f p (j+1)) := by
    rintro ⟨a,b⟩
    obtain ⟨l,_,_,hl⟩ := (mem_filter.mp a).2
    obtain ⟨r,_,_,hr⟩ := (mem_filter.mp b).2
    apply miss
    intro d
    have inv : f.turnBit (f.turnBit d) = d := by unfold FrameOf.turnBit; cases f.reverse <;> cases d <;> rfl
    rw [← site,← inv]
    cases f.turnBit d
    · exact ⟨l,zero_pair (c := false) hl⟩
    · exact ⟨r,zero_pair (c := true) hr⟩
  rintro ⟨i,x⟩ hx ⟨k,y⟩ hy (ei : i = 0) (ek : k = 0)
  subst i k
  have possible : ∀ z : Fin 33, (0,z) ∈ pool f p (j+1) → z = 0 ∨ z = 1 := by
    intro z hz
    have h : z.val ≤ 1 := (mem_filter.mp (mem_filter.mp hz).1).2
    omega
  rcases possible x hx with rfl|rfl <;> rcases possible y hy with rfl|rfl
  · rfl
  · exact (ends ⟨hx,hy⟩).elim
  · exact (ends ⟨hy,hx⟩).elim
  · rfl

theorem route {w : Path} {j : ℕ} (site : f.site = Sibling w j) (miss : ¬ Immediate p w j) :
    ∃ xs, Enumerated xs ∧ xs.toFinset ⊆ pool f p (j+1) ∧
      covered xs.toFinset = covered (pool f p (j+1)) ∧
      (xs ∈ triples ↔ xs.length = 3 ∧ ∀ n ∈ range 128, n ∈ covered xs.toFinset) := by
  obtain ⟨xs,e,sub,cov⟩ := enumerate _ (filter_subset _ _) (single_zero site miss)
  exact ⟨xs,e,sub,cov,triple_iff e⟩

def gaps (S : Finset Arc) : Finset ℤ :=
  (Ico 0 512).filter fun z => z.toNat / 4 ∉ covered S

theorem late_marker {S : Finset Arc} (eq : covered S = covered (pool f p t))
    {z : ℤ} (gap : z ∈ gaps S) (hit : f.blocked p t 9 z) :
    ∃ i, 6 ≤ i ∧ i < 9 ∧ ∃ x l, f.marker p t i x l ∧ FrameOf.covers i x 9 z := by
  obtain ⟨i,lt,x,l,mark,cov⟩ := hit
  by_cases late : 6 ≤ i
  · exact ⟨i,late,lt,x,l,mark,cov⟩
  obtain ⟨bound,absent⟩ := mem_filter.mp gap
  have zz := mem_Ico.mp bound
  rw [eq] at absent
  have xx := mark.1
  have small : x.toNat ≤ 2^i := by
    have up := mark.2.1
    unfold Geometry.size at up
    exact_mod_cast (show (x.toNat : ℤ) ≤ 2^i by omega)
  have top : 2^i ≤ 32 := (Nat.pow_le_pow_right (by decide) (show i ≤ 5 by omega) :
    (2:ℕ)^i ≤ 2^5)
  let y : Arc := (⟨i,by omega⟩,⟨x.toNat,by omega⟩)
  exfalso
  apply absent
  refine mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,small⟩,l,?_⟩,?_⟩
  · simpa [y,Int.toNat_of_nonneg xx] using mark
  · apply mem_Ico.mpr
    change (2*x.toNat-1) * 2^(6-i) ≤ z.toNat/4 ∧
      z.toNat/4 < min 128 ((2*x.toNat+1) * 2^(6-i))
    have ii : i ≤ 5 := by omega
    interval_cases i <;> norm_num [FrameOf.covers,Geometry.size] at cov ⊢ <;> omega

variable [Fintype H]

theorem demand_bound (j : ℕ) (hj : j ≤ 27)
    (joined : Joined p (46-(j+1)) (j+1) f.site) (unseen : ¬ Visited p (j+1) f.site)
    (K : ℕ → ℕ) (known : ∀ s, 1 ≤ s → s ≤ 43 → (Wave.known p s).card ≤ K s)
    (S : Finset Arc) :
    demand K (Fintype.card H) (fun h => (resid h (gaps S)).card) ≤
      ((gaps S).filter fun z => f.blocked p (j+1) 9 z).card := by
  apply demand_le (j := j) hj
  intro h lo hi
  exact cells_bound f p (j+1) joined unseen h (by omega) (gaps S)
    (fun _ hz => mem_Ico.mp (mem_filter.mp hz).1) K (known _ (by omega) (by omega))

#print axioms route
#print axioms late_marker
#print axioms demand_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
