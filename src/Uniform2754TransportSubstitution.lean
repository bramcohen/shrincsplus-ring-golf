import Uniform2754TransportConditional
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {K S : Type} (a : K → Accepted) (x : K × Coord → Label)

def changed : Output K → Label
  | .nonce k b c i => Site.rename (pick (pick (a k).chosen b) c)
      (x (k,.inl (b,c,7))) ((a k).quarters b c).first i
  | .q k b c d i => Site.rename (pick (pick (a k).chosen b) c)
      (x (k,.inl (b,c,⟨d.val,by omega⟩))) (((a k).quarters b c).atDegree d.val) i
  | .pair k b p => Site.rename (pick (a k).chosen b)
      (x (k,.inr (b,6))) ((a k).halves b).first p
  | .h k b d p => if h : 0 < d.val then Site.rename (pick (a k).chosen b)
      (x (k,.inr (b,⟨d.val-1,by omega⟩))) (((a k).halves b).atDegree d.val) p
    else ((a k).halves b).atDegree 0 p

theorem change_chosen (j) : changed a x (chosen a j) = x j := by
  rcases j with ⟨k,⟨b,c,d⟩ | ⟨b,d⟩⟩
  · simp only [chosen]
    split
    · simp [changed,Site.rename]
    · have : d = 7 := Fin.ext (by simp; omega)
      subst d; simp [changed,Site.rename]
  · simp only [chosen]
    split
    · simp [changed,Site.rename]
    · have : d = 6 := Fin.ext (by simp; omega)
      subst d; simp [changed,Site.rename]

theorem change_other (o : Output K) (h : ∀ j, chosen a j ≠ o) :
    changed a x o = saved a o := by
  cases o with
  | nonce k b c i =>
    specialize h (k,.inl (b,c,7))
    simp [chosen] at h
    simp [changed,saved,Site.rename,Ne.symm h]
  | q k b c d i =>
    specialize h (k,.inl (b,c,⟨d.val,by omega⟩))
    simp [chosen,d.isLt] at h
    simp [changed,saved,Site.rename,Ne.symm h]
  | pair k b p =>
    specialize h (k,.inr (b,6))
    simp [chosen] at h
    simp [changed,saved,Site.rename,Ne.symm h]
  | h k b d p =>
    by_cases hd : 0 < d.val
    · specialize h (k,.inr (b,⟨d.val-1,by omega⟩))
      simp [chosen,Nat.sub_add_cancel hd,d.isLt] at h
      simp [changed,saved,Site.rename,hd,Ne.symm h]
    · have : d = 0 := Fin.ext (by simp; omega)
      subst d; rfl

variable [Fintype K] (w : Layout K) (u : Setup K S)
theorem changed_read {T U : Table} (ht : w.FromTable a u T)
    (orig : w.observes a u (original (w.build a u)) T) (obs : w.observes a u x U)
    {o : Output K} (ho : examined a o) (hr : w.read o ∈ w.logAt a u u.fixed) :
    w.reducedAt a u x U (w.read o) = changed a x o := by
  by_cases sel : ∃ j, chosen a j = o
  · obtain ⟨j,rfl⟩ := sel
    rw [change_chosen]
    exact obs.1 j
  · rw [change_other a x o (not_exists.mp sel),←w.saved_answer a u T ht ho]
    have hn : ∀ j, w.addr a j ≠ w.read o := fun j e => sel ⟨j,w.rinj e⟩
    have hd : w.read o ∈ w.domain a u := List.mem_toFinset.mpr
      ((w.ordinary_iff a _ _).mpr ⟨hr,hn⟩)
    have e := (obs.2 _ hd).trans (orig.2 _ hd).symm
    have hs : w.hidden a (w.read o) ≠ true := fun h => (not_exists.mpr hn) ((w.hidden_eq a _).mp h)
    simp only [output,if_neg hs] at e
    cases o <;> exact Option.some.inj e

#print axioms changed_read
end
end Uniform2754.Menu.Transport.QueueSite.Layout
-- probe orig032 1231
