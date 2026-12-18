import Uniform2754OutsideTriplePhysicalAlternate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Mandatory
open Contacts Cover Batch Paths Finset
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000

/-- One common site, before knowing which of the three original roles pays.
A prescribed near bit is already part of the start. -/
def joint (s : Fin 3) (d : ℕ) :=
  if d < 9 then 0 else if d = 9 then 4*2^far s else if d = 10 then 8
  else if d = 11 then 3+far s+2*near s else if d = 12 then 3+near s else 3

def excess (s : Fin 3) (d : ℕ) :=
  if d < 9 then 0 else if d = 9 then 4*2^far s-1 else if d = 10 then 6+near s
  else if d = 11 then 1+far s+2*near s else if d = 12 then near s else 0

def surplus (x : Column) := (x.1-1)+(x.2.1-1)+(x.2.2-1)

private theorem finalMenu (s : Fin 3) (d : ℕ) (late : 10 ≤ d) :
    peak (choices (far s) (near s) (clip d)) surplus = excess s d ∧
    peak (choices (far s) (near s) (clip d)) single = joint s d := by
  by_cases h : 13 ≤ d
  · have e : clip d = 13 := by unfold clip;omega
    rw [e,excess,joint]
    simp only [if_neg (by omega : ¬ d < 9),if_neg (by omega : d ≠ 9),
      if_neg (by omega : d ≠ 10),if_neg (by omega : d ≠ 11),if_neg (by omega : d ≠ 12)]
    fin_cases s <;> decide +kernel
  interval_cases d <;> fin_cases s <;> decide +kernel

private theorem bound (s : Fin 3) (bit d y : ℕ) (hb : bit ≤ 1) (lo : 2 ≤ d)
    (hy : y < 2049) (hw : d ≤ 9 → Physical.alternate d y) :
    surplus (profile (far s) (near s) d bit y) ≤ excess s d ∧
    single (profile (far s) (near s) d bit y) ≤ joint s d := by
  by_cases late : 10 ≤ d
  · obtain ⟨v,h,e,f,g⟩ := menuPoint (age:=d) (bit:=bit) (y:=y) (shapes s) le_rfl
      ⟨lo,hb,hy,by omega⟩
    obtain ⟨a,b⟩ := finalMenu s d late
    rw [←a,←b]
    exact ⟨le_trans (by unfold surplus;omega) (peakGe h surplus),
      le_trans (by unfold single;omega) (peakGe h single)⟩
  have hi : d ≤ 9 := by omega
  have mid := noMiddle lo hi (Or.inr (hw hi))
  have near0 := Physical.noNearEither (shapes s).2.1 hb lo hi (hw hi)
  unfold surplus single profile
  rw [mid,near0]
  by_cases h : d=9
  · subst d
    have t := (calendar (shapes s) lo hi (Or.inr (hw hi))).1
    simp only [profile,if_pos] at t
    simp [excess,joint]
    omega
  rw [noFar (shapes s).1 lo (by omega) (Or.inr (hw hi))]
  simp

theorem jointPrice (s : Fin 3) (bit d y : ℕ) (hb : bit ≤ 1) (lo : 2 ≤ d)
    (hy : y < 2049) (hw : d ≤ 9 → Physical.alternate d y) :
    inj1 (endpoint (far s) (near s) d bit y) ≤ (joint s d:ℚ)/2048 := by
  have a := pointFee 1024 (d-far s) y
  have b := pointFee 1025 (d-1) y
  have c := pointFee ((1024+2^near s)*2+bit) (d-near s-1) y
  unfold inj1
  rw [Fin.sum_univ_three]
  refine (add_le_add (add_le_add a b) c).trans ?_
  rw [←add_div,←add_div,←Nat.cast_add,←Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (bound s bit d y hb lo hy hw).2) (by norm_num)

private theorem component (x n y : ℕ) :
    max 0 (hit x n y * 2048 - 1) ≤ ((price x n y-1:ℕ):ℚ) := by
  have h := pointFee x n y
  have e : (price x n y:ℚ) ≤ ((price x n y-1:ℕ):ℚ)+1 := by exact_mod_cast (by omega : price x n y ≤ price x n y-1+1)
  exact max_le (by positivity) (by linarith)

theorem subsetPrice (s : Fin 3) (bit d y : ℕ) (hb : bit ≤ 1) (lo : 2 ≤ d)
    (hy : y < 2049) (hw : d ≤ 9 → Physical.alternate d y) (S : Finset (Fin 3)) :
    ∑ i ∈ S, max 0 (endpoint (far s) (near s) d bit y i * 2048 - 1)
      ≤ (excess s d:ℚ) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => le_max_left _ _)) ?_
  rw [Fin.sum_univ_three]
  refine (add_le_add (add_le_add (component 1024 (d-far s) y) (component 1025 (d-1) y))
    (component ((1024+2^near s)*2+bit) (d-near s-1) y)).trans ?_
  rw [←Nat.cast_add,←Nat.cast_add]
  exact Nat.cast_le.mpr (bound s bit d y hb lo hy hw).1

#print axioms subsetPrice
theorem headPrice {j : ℕ} {k : Fin 3} {r : Ticket} (z : Physical.Head k r j)
    (s : Fin 3) (b : Bool) :
    ∃ y : ℕ, y < 2049 ∧ (firstFrame k r j).atSite z.d (z.path.site (j+1+z.d)) y ∧
      inj1 (endpoint (far s) (near s) z.d b.toNat y) ≤ (joint s z.d:ℚ)/2048 := by
  obtain ⟨y,hy,hw,e⟩ := z.lands
  exact ⟨y,hy,e,jointPrice s _ _ y (by cases b <;> decide) z.low hy hw⟩

#print axioms jointPrice
#print axioms headPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Mandatory
