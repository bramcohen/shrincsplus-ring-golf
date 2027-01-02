import ReaderLinkChronology2752

/-! ReaderLinkChronology2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

namespace Schedule
variable (s : Schedule N) {rate : ℚ} (b : Targets rate)

theorem linkEarlier {v u j : Fin N} (vu : v < u) (uj : u < j)
    (t : Words N) (a : Answer) :
    s.Link u v (Function.update t j a) → s.Link u v t := by
  unfold Link
  rw [s.past u j uj.le,s.past v j (vu.trans uj).le,Function.update_of_ne uj.ne]
  exact id

theorem uniqueLater {v i j : Fin N} {t : Words N} (hi : s.Link v i t) (hj : s.Link v j t) :
    i = j := by
  obtain ⟨q,r,h,k,e⟩ := hi
  obtain ⟨q',r',h',k',e'⟩ := hj
  have eq := Option.some.inj (h.symm.trans h')
  subst q'
  have eq' := Option.some.inj (e.symm.trans e')
  subst r'
  exact s.once t i j r k k'

theorem forwardPrior {v i j : Fin N} (vi : v < i) (ij : i ≤ j)
    (t : Words N) (a : Answer) :
    s.Link v i (Function.update t j a) → s.Link v i t := by
  unfold Link
  rw [s.past i j ij,s.past v j (vi.le.trans ij),
    Function.update_of_ne (lt_of_lt_of_le vi ij).ne]
  exact id

def Window (v : Fin N) (range : Fin N → Prop) (t : Words N) :=
  ∃ j, range j ∧ s.Link v j t ∧ s.Terminal b j t

theorem windowRead (v : Fin N) (range : Fin N → Prop) (after : ∀ j, range j → v < j)
    (prior : Words N → Prop)
    (early : ∀ j, range j → ∀ t a, prior (Function.update t j a) → prior t) :
    ReadAfter prior (fun t => prior t ∧ s.Window b v range t) rate := by
  refine predictable (fun j t => prior t ∧ range j ∧ s.Link v j t)
    (fun j t => b.values (s.ask j t)) ?_ ?_ (fun _ _ g => g.1) ?_ ?_ (fun _ _ => b.bound _)
  · rintro t ⟨pre,j,ok,link,term⟩
    exact ⟨j,⟨pre,ok,link⟩,term⟩
  · exact fun _ _ _ g h => s.uniqueLater g.2.2 h.2.2
  · rintro j t a ⟨pre,ok,link⟩
    exact ⟨early j ok t a pre,ok,s.forwardPrior (after j ok) le_rfl t a link⟩
  · intro i t a
    rw [s.past i i le_rfl]

theorem bareWindow (v : Fin N) (range : Fin N → Prop) (after : ∀ j, range j → v < j) :
    ReadAfter (fun _ => True) (s.Window b v range) rate := by
  simpa only [true_and] using
    s.windowRead b v range after (fun _ => True) (fun _ _ _ _ _ => trivial)

theorem beforeLink {v u : Fin N} (vu : v < u) :
    InOrder (fun t => s.Window b v (fun j => v < j ∧ j < u) t ∧ s.Link u v t) rate := by
  let range := fun j => v < j ∧ j < u
  refine ⟨s.Window b v range,.inr ⟨s.bareWindow b v range (fun _ h => h.1),s.linkRead vu _ ?_⟩⟩
  rintro t a ⟨j,ok,link,term⟩
  exact ⟨j,ok,s.forwardPrior ok.1 ok.2.le t a link,s.terminalEarlier b ok.2 t a term⟩

theorem afterLink {v u : Fin N} (vu : v < u) :
    InOrder (fun t => s.Link u v t ∧ s.Window b v (fun j => u < j) t) rate := by
  have link : ReadAfter (fun _ => True) (s.Link u v) (floorQ ^ 2) := by
    simpa only [true_and] using s.linkRead vu (fun _ => True) (fun _ _ _ => trivial)
  exact ⟨s.Link u v,.inl ⟨link,s.windowRead b v (fun j => u < j) (fun _ h => vu.trans h)
    (s.Link u v) (fun _ h => s.linkEarlier vu h)⟩⟩

#print axioms linkEarlier
#print axioms uniqueLater
#print axioms forwardPrior
#print axioms windowRead
#print axioms bareWindow
#print axioms beforeLink
#print axioms afterLink
end Schedule
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
