import Alias29PinFlexSelect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

variable {a : H → Path} {s J : ℕ} {d : Fin 4}
def exposed (a : Path) (w : Path) (s : ℕ) (d : Fin 4) :=
  ¬Models a w s .dark ∨ ∃ c : Fin 4,c.val<d.val ∧
    ∃ j ≤ 8,∃ x,x < size j ∧ markAt a w (s+c.val) j x
theorem clash {a : Path} {j : ℕ} {x : ℤ}
    (e : exposed a w s d) (m : markAt a w (s+d.val) j x) (b : x < size j)
    (l : j ≤ 8) : 9 ≤ d.val+j := by
  by_contra! bad
  rcases e with e|⟨c,h,k,t,y,u,v⟩
  · exact e (outside (i:=d.val) ⟨j,l,by omega,x,b,m⟩ d.isLt)
  rw [show s+d.val=s+c.val+1+(d.val-c.val-1) by omega] at m
  have := (laterOuter v t u m b).1
  omega
def scoreAt (a : H → Path) (w : Path) (s : ℕ) (d : Fin 4) (J : ℕ) :=
  Wave.score (frame w (s+d.val)) (paths a) (s+d.val+1) J
theorem overlap (h : J ≤ 8) (i : H) (e : exposed (a i) w s d) :
    scoreAt a w s d J i ≤ 2^(d.val+1)-2^(9-J) := by
  by_cases pos : 0 < scoreAt a w s d J i
  · unfold scoreAt at pos ⊢
    obtain ⟨j,b,x,m,l,u,t⟩ := Wave.chosen pos
    have p := size_pos j
    have c := clash e (j:=j) (x:=x) m (by omega) (by omega)
    rw [u]
    exact Nat.sub_le_sub_right ((Wave.widthLimit _ _ _ _ l).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))) _
  omega
theorem trimOverlap (h : J ≤ 8) {A : Finset H} {n : ℕ}
    (old : ∀ i ∈ A,exposed (a i) w s d)
    (low : n ≤ ∑ i,scoreAt a w s d J i) :
    ∃ V,Disjoint A V ∧ Wave.Selection (fun i => if i ∈ A then 0 else scoreAt a w s d J i)
      (n-A.card*(2^(d.val+1)-2^(9-J))) V := by
  let f := scoreAt a w s d J
  let g := fun i => if i ∈ A then 0 else f i
  let k := n-A.card*(2^(d.val+1)-2^(9-J))
  have l : k ≤ ∑ i,g i := by
    have u : ∑ i ∈ A,f i ≤ A.card*(2^(d.val+1)-2^(9-J)) := by
      simpa using (sum_le_sum (s:=A) fun i hi => overlap h i (old i hi))
    have p : ∑ i,f i = (∑ i ∈ A,f i) + ∑ i,g i := by
      have eq := sum_filter_add_sum_filter_not univ (fun i => i ∈ A) f
      simpa [sum_filter,g] using eq.symm
    change n ≤ ∑ i,f i at low
    unfold k;omega
  obtain ⟨V,hv⟩ := Wave.select l
  refine ⟨V,disjoint_left.mpr ?_,hv⟩
  intro i hi hv1
  have z := hv.trim i hv1
  have gg : g i=0 := if_pos hi
  rw [gg,add_zero] at z
  exact (not_lt.mpr hv.paid) z
#print axioms trimOverlap

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
