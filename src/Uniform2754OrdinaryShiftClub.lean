import Uniform2754OrdinaryShiftRoster
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Full2754.Positive
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section

open Ordinary2754.Second
def stripOffsets (j n : ℕ) := (Ico (1:ℤ) (size j)).filter fun x => fee j x - 2 = n
def stripHit (a w : Path) (i j n : ℕ) :=
  ∃ x, 0 < x ∧ x < size j ∧ markAt a w i j x ∧ fee j x - 2 = n
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

variable {u b i j J n : ℕ} {key : X → Fin u} {U V : Finset X} {v : Status} {M N : ℚ}
theorem stripClub (hw : (w.site 0).val < u) (old : Paired.History p key w U b M v)
    (lo : 4*b ≤ i) (hi : i < 36) (small : j ≤ 8)
    (sub : V ⊆ U) (group : ∀ a ∈ V,stripHit (p a) w i j n)
    (low : 0 ≤ N) (price : M*startCost u b i j v ≤ N) :
    InteriorClub p w V i j N := by
  refine ⟨hi,small,low,?_,?_⟩
  · intro a ha
    obtain ⟨x,l,r,m,_⟩ := group a ha
    exact ⟨x,l,r,m.2.2⟩
  intro T st eq
  rcases T.eq_empty_or_nonempty with z|⟨a,ha⟩
  · intro R sr _
    have e : R=∅ := eq_empty_of_forall_notMem (fun x hx => by have := sr hx; simp [z] at this)
    rw [e,card_empty,Nat.cast_zero,zero_mul];exact low
  have link : ready b (i+1+j) v ∧ startCost u b i j v=startPin u b (i+1+j) v := by
    cases v with
    | pending => exact ⟨trivial,rfl⟩
    | centered => exact ⟨by change 4*b ≤ i+1+j;omega,rfl⟩
    | released y d r m =>
      obtain ⟨_,hy,hd,ok,k,_⟩ := old.2
      obtain ⟨x,l,t,m,_⟩ := group a (st ha)
      have h := size_pos j
      have w1 := minAgeBound (i:=i) (j:=j) (x:=x) (rev:= !w.dir i) (by omega)
        (k a (sub (st ha))) ok ⟨l.le,by omega,m.2.2⟩
      exact ⟨by change 4*y+d+1 ≤ i+1+j;omega,if_neg (by omega)⟩
  rw [link.2] at price
  exact sparseMono p (initialPin hw old (st.trans sub) link.1 (by omega)
    (y:=(p a).site (i+1+j)) (fun x hx => eq x hx a ha)) (Subset.refl _) price

theorem stripInput (hw : (w.site 0).val < u) (old : Paired.History p key w U b M v)
    (lo : 4*b ≤ i) (hi : i < 36) (small : j ≤ 8) (l : 26 ≤ i)
    (sub : V ⊆ U) (group : ∀ a ∈ V,stripHit (p a) w i j n)
    (low : 0 ≤ N) (price : M*startCost u b i j v ≤ N) :
    Input p w V .pending (fun flag => if flag then reused i j N else (stripOffsets j n).card*N) := by
  apply (stripClub hw old lo hi small sub group low price).ticket l
  intro a ha
  obtain ⟨x,le,lt,m,e⟩ := group a ha
  refine ⟨x,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,lt⟩,e⟩,?_⟩
  exact locate m.2.2
#print axioms stripInput
end
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Full2754.Positive
