import Uniform2752InteriorBandOrder

/-! JointPrefixRank2752. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
set_option autoImplicit false
variable {Λ : Type}
def shifted (j : Nat) (x : Record Λ) := moved j (4*(x.date/4)) x
def phase (j : Nat) (x : Record Λ) :=
  8*(x.date/4) + 4*(shifted j x).toNat + x.date%4
def ordinal (j N : Nat) (x : Record Λ) (i : Nat) := phase j x * N + i

variable {j N i k : Nat} {x y : Record Λ}

theorem phaseLt (hi : i < N) (lt : phase j x < phase j y) :
    ordinal j N x i < ordinal j N y k := by
  have e := Nat.mul_le_mul_right N lt
  rw [Nat.succ_mul] at e
  unfold ordinal
  omega

theorem ordinalEq (hi : i < N) (hk : k < N)
    (e : ordinal j N x i = ordinal j N y k) : x.date = y.date ∧ i = k := by
  have same : phase j x = phase j y := by
    rcases Nat.lt_trichotomy (phase j x) (phase j y) with h|h|h
    · exact False.elim ((Nat.ne_of_lt (phaseLt hi h)) e)
    · exact h
    · exact False.elim ((Nat.ne_of_lt (phaseLt hk h)) e.symm)
  unfold ordinal at e
  rw [same] at e
  refine ⟨?_,by omega⟩
  unfold phase at same
  cases hx : shifted j x <;> cases hy : shifted j y <;> simp only [hx,hy,Bool.toNat_false,Bool.toNat_true] at same <;> omega

theorem birthLt (hi : i < N) (birth : x.slot = none) (lt : x.date < y.date) :
    ordinal j N x i < ordinal j N y k := by
  apply phaseLt hi
  have eb : shifted j x = false := by simp [shifted,moved,birth]
  unfold phase
  rw [eb,Bool.toNat_false]
  omega

theorem blockLt {t : Nat} (hi : i < N) (birth : x.slot = none)
    (site : y.slot = some t) (late : j < t) (start : t ≤ y.date)
    (lt : x.date < 4*(t/4)+4) : ordinal j N x i < ordinal j N y k := by
  by_cases h : x.date < y.date
  · exact birthLt hi birth h
  have eb : shifted j x = false := by simp [shifted,moved,birth]
  have ey : shifted j y = true := by simp [shifted,moved,site]; omega
  apply phaseLt hi
  unfold phase
  rw [eb,ey,Bool.toNat_false,Bool.toNat_true]
  omega

theorem stableLt (hi : i < N) (status : shifted j x = shifted j y)
    (lt : x.date < y.date ∨ x.date = y.date ∧ i < k) :
    ordinal j N x i < ordinal j N y k := by
  rcases lt with h|⟨h,le⟩
  · apply phaseLt hi
    unfold phase
    rw [status]
    omega
  · unfold ordinal phase
    rw [status,h]
    omega

#print axioms phaseLt
#print axioms ordinalEq
#print axioms birthLt
#print axioms blockLt
#print axioms stableLt

theorem ordinalInj {ι : Type} (S : Finset ι) (r : ι → Record Λ) (tie : ι → Nat)
    (bound : ∀ u ∈ S, tie u < N)
    (unique : ∀ u ∈ S, ∀ v ∈ S, (r u).date = (r v).date → tie u = tie v → u = v) :
    Set.InjOn (fun u => ordinal j N (r u) (tie u)) ↑S := by
  intro u hu v hv eq
  obtain ⟨d,t⟩ := ordinalEq (bound u hu) (bound v hv) eq
  exact unique u hu v hv d t

#print axioms ordinalInj
end Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
