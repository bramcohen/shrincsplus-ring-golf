import Uniform2754LateWeightedRoom
import Uniform2754LateExactPrefixFlags

/-! A date can only see flags set on earlier dates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


variable {s : State} {r : Row} {t : ℕ} {w : Move}

structure Valid (r : Row) (t : ℕ) (s : State) : Prop extends Room r s where
  history : ∀ i, s.flags.testBit i → ∃ u < t, r.start ≤ u ∧ slot r u = i
  final : t = r.last+1 → s.center ≠ 0 → s.flags.testBit 3

theorem Valid.first {k : ℕ} (h : k ≤ r.lanes) :
    Valid r 0 ⟨k,k,false,0,0,{}⟩ := by
  refine ⟨⟨le_rfl,h⟩,?_,?_⟩ <;> simp

theorem Valid.reset (h : Valid r t s) : Valid r t (s.reset r t) := by
  refine ⟨h.toRoom.reset _,?_,?_⟩ <;> unfold State.reset <;> split
  · exact h.history
  · exact h.history
  · exact h.final
  · exact h.final

theorem Valid.fresh (h : Valid r t s) (e : t%4 = 0) :
    s.flags.testBit (slot r t) = false := by
  by_contra! hit
  obtain ⟨u,hu,lo,eq⟩ := h.history (slot r t) (by simpa using hit)
  have := (slot_eq r lo (by omega : r.start ≤ t)).mp eq
  omega

theorem Reach.last (g : Reach r t s w) (e : t = r.last)
    (nz : w.center ≠ 0) : signal r t s w := by
  obtain ⟨i,_,stop,mode,hm,hw⟩ := g
  have lim := slot_late r (le_of_eq e) (by omega)
  simp only [moves,e,beq_self_eq_true,Bool.true_or,if_true,List.mem_singleton] at hw
  subst w
  simp only at nz
  refine ⟨lim.1,?_⟩
  cases p : s.pending
  · simp [modes,p] at hm
    have m : mode = 0 := by omega
    simp [m,stop e] at nz
    exact Or.inr ⟨by unfold Row.block; omega,Or.inl nz⟩
  · exact Or.inl rfl

theorem Valid.next (h : Valid r t s) (g : Reach r t s w) (m : Marks) :
    Valid r (t+1) (target r t s m w) := by
  refine ⟨g.room h.toRoom m,?_,?_⟩
  · intro i hi
    rcases (flag_update _ _ _ _ _ _).mp hi with old|⟨on,eq⟩
    · obtain ⟨u,hu,rest⟩ := h.history i old
      exact ⟨u,by omega,rest⟩
    · exact ⟨t,by omega,on.1,eq⟩
  · intro eq nz
    have e : t = r.last := by omega
    exact (flag_update _ _ _ _ _ _).mpr (Or.inr ⟨g.last e nz,
      (slot_late r (le_of_eq e) (by omega)).2.1.mpr (by unfold Row.block; omega)⟩)

#print axioms Valid.next
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
