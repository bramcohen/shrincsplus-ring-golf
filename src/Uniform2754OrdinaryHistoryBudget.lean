import Uniform2754OrdinaryHistoryMuted
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
open Contacts Cover Finset Paired Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
variable {H : Type} [Fintype H] [DecidableEq H] {a : H → Path} {w : Path} {d : Fin 4}
  {r : H → Choice} {b : H → Run} {s : H → ℕ} {K : ℕ}

def withheld (d : Fin 4) : Choice → ℕ
  | .plain .dark => 0
  | .plain _ => 2^(d.val+1)-2
  | .muted .. => 2^(d.val+2)-2

def openOwners (r : H → Choice) (b : H → Run) :=
  univ.filter fun i => r i=.plain .dark ∧ b i=.dark

theorem idleNext {a : Path} {b : Run} {j : ℕ} {x : ℤ}
    (h : markAt a w (28+d.val) j x) (l : j ≤ 8) (u : x < size j)
    (m : Models a w 32 b) : b=.dark := by
  by_contra ne
  obtain ⟨_,lo,hi⟩ := Run.span m.1 ne
  exact Run.definite m.1 le_rfl lo (((m.2 _ (lo.trans_le hi)).symm).trans
    (afterSilent h l u (by omega : 28+d.val<32+b.first) (by omega)))

omit [DecidableEq H] in
theorem rootOpen {i : H} (h : markAt (a i) w (28+d.val) 0 0)
    (e : Choice.Matches (a i) w 28 (r i)) (early : before (r i) d)
    (m : Models (a i) w 32 (b i)) : i ∈ openOwners r b := by
  refine mem_filter.mpr ⟨mem_univ _,?_,idleNext h (by decide) (by decide) m⟩
  by_contra bad
  have := notFreeAge e early bad h (by decide) (by decide)
  omega

omit [DecidableEq H] in
theorem costLimit {i : H} {j : ℕ} {x : ℤ} (e : Choice.Matches (a i) w 28 (r i))
    (early : before (r i) d) (m : Models (a i) w 32 (b i)) (unavailable : i ∉ openOwners r b)
    (l : j ≤ 8) (h : markAt (a i) w (28+d.val) j x) (u : x < size j) (width : ℕ) :
    Wave.amount width 10 j x - 2 ≤ withheld d (r i) := by
  have used : r i ≠ .plain .dark := fun p =>
    unavailable (mem_filter.mpr ⟨mem_univ _,p,idleNext h l u m⟩)
  have upper := mutedCap e early used h l u width
  cases c : r i with
  | muted => exact upper
  | plain z =>
    rw [c] at e used
    have ne : z ≠ .dark := fun t => used (congrArg Choice.plain t)
    have ex : exposed (a i) w 28 d := by
      left
      intro dark
      obtain ⟨_,lo,hi⟩ := Run.span (r:=z) e.1.1 ne
      exact Run.definite (r:=z) e.1.1 le_rfl lo (((e.1.2 _ (lo.trans_le hi)).symm.trans
        (dark.2 _ (lo.trans_le hi))))
    have := clash ex h u l
    have eq : withheld d (.plain z) = 2^(d.val+1)-2 := by cases z <;> first | rfl | contradiction
    rw [eq]
    exact Nat.sub_le_sub_right ((Wave.widthLimit _ _ _ _ (by omega : j<10)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))) _

theorem availableCredit (e : ∀ i,Choice.Matches (a i) w 28 (r i))
    (early : ∀ i,before (r i) d) (m : ∀ i,Models (a i) w 32 (b i))
    (paid : K ≤ ∑ i,s i)
    (hits : ∀ i, 0<s i → ∃ j ≤ 8,∃ x,markAt (a i) w (28+d.val) j x ∧
      x < size j ∧ ∃ width,s i ≤ Wave.amount width 10 j x-2) :
    K - (∑ i,withheld d (r i)) ≤ ∑ i ∈ openOwners r b,s i := by
  have h : K ≤ ∑ i,((if i ∈ openOwners r b then s i else 0)+withheld d (r i)) := by
    refine paid.trans (sum_le_sum (fun i _ => ?_))
    split
    · exact Nat.le_add_right _ _
    rename_i bad
    rw [zero_add]
    by_cases p : 0<s i
    · obtain ⟨j,l,x,h,u,t,v⟩ := hits i p
      exact v.trans (costLimit (e i) (early i) (m i) bad l h u t)
    omega
  rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter] at h
  omega

#print axioms rootOpen
#print axioms availableCredit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
