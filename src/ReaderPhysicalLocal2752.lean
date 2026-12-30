import ReaderPhysicalSupplier2752
import Uniform2752NonceUpperMatch

/-! ReaderPhysicalSupplier2752.md, agreement on the selected names. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Calls.Wire (widen)
open Physical (Slot packed position_inj)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

abbrev Hide := History CappedWriter.size → Slot → Prop

def Cache.hidden (c : Cache) (hide : Hide) (es : History CappedWriter.size) : Var → Prop
  | none => False
  | some s => c.valid s.val ∧ hide es s.val

def Cache.install (c : Cache) (profile : P → Fin 3) (cap : ℕ → ℕ) (hide : Hide)
    (d : Menu Var) : Menu Var :=
  {d with profile := profile, cap := cap, active := c.active, visits := c.examined,
    hidden := c.hidden hide}

structure Supplied (c : Cache) (k : P → Fin 3) (A : ℕ → ℕ) (h : Hide) (d : Menu Var) : Prop where
  profile : d.profile = k
  cap : d.cap = A
  active : d.active = c.active
  visits : d.visits = c.examined
  hidden : d.hidden = c.hidden h

theorem Cache.installed (c : Cache) (k : P → Fin 3) (A : ℕ → ℕ) (h : Hide) (d : Menu Var) :
    Supplied c k A h (c.install k A h d) := ⟨rfl,rfl,rfl,rfl,rfl⟩

structure Agrees (z : P) (c b : Cache) (h g : Hide) : Prop where
  success : c.success z ↔ b.success z
  labels : ∀ s : Slot, s.p = widen (packed z) → c.labels s = b.labels s
  chosen : ∀ s : Slot, s.p = widen (packed z) → c.chosen s = b.chosen s
  hidden : ∀ s : Slot, s.p = widen (packed z) → ∀ es, h es s ↔ g es s

variable {z p : P} {c b : Cache} {h g : Hide} {s : Slot}
    {k : P → Fin 3} {A : ℕ → ℕ} {d e : Menu Var}

theorem Agrees.active (a : Agrees z c b h g) : c.active z ↔ b.active z := by
  unfold Cache.active
  rw [a.success]
  refine and_congr Iff.rfl ?_
  exact forall_congr' fun t => forall_congr' fun hp => by rw [a.labels t hp]

theorem Cache.live_iff (x : Cache) (hp : s.p = widen (packed z)) :
    x.live s ↔ x.active z := by
  refine ⟨?_,fun hz => ⟨z,hp,hz⟩⟩
  rintro ⟨y,hy,ok⟩
  have eq : y = z := position_inj (hy.symm.trans hp)
  exact eq ▸ ok

theorem Agrees.valid (a : Agrees z c b h g) (hp : s.p = widen (packed z)) :
    c.valid s ↔ b.valid s := by
  unfold Cache.valid
  rw [c.live_iff hp,b.live_iff hp,a.active,a.labels s hp,a.chosen s hp]

theorem Agrees.picked (a : Agrees z c b h g) (hp : s.p = widen (packed z))
    (x : Supplied c k A h d) (y : Supplied b k A g e) : slotInfo d s = slotInfo e s := by
  unfold slotInfo indexOfSlot
  rw [x.visits,y.visits,x.hidden,y.hidden]
  dsimp only [Cache.examined]
  have v := a.valid hp
  by_cases form : VariableSlot s
  · by_cases good : c.valid s
    · have other := v.mp good
      simp only [Cache.selected,dif_pos form,if_pos good,if_pos other,Option.getD_some,
        Cache.value,Cache.excluded,Cache.hidden,a.labels s hp,a.chosen s hp,v,a.hidden s hp]
    · have other := mt v.mpr good
      simp only [Cache.selected,dif_pos form,if_neg good,if_neg other,Option.getD_none,
        Cache.value,Cache.excluded,Cache.hidden]
  · simp only [Cache.selected,dif_neg form,Option.getD_none,Cache.value,Cache.excluded,Cache.hidden]

theorem Supplied.matchOf (x : Supplied c k A h d) (y : Supplied b k A g e)
    (point : d.point = e.point) (away : ∀ z, z ≠ p → Agrees z c b h g)
    (upper : UpperMatch d e) : MenuMatch p d e where
  point := point
  profile := x.profile.trans y.profile.symm
  cap := x.cap.trans y.cap.symm
  active := fun z ne => by rw [x.active,y.active]; exact (away z ne).active
  picked := fun z ne _ _ hp => (away z ne).picked hp x y
  upper := upper

#print axioms Cache.installed
#print axioms Agrees.active
#print axioms Cache.live_iff
#print axioms Agrees.valid
#print axioms Agrees.picked
#print axioms Supplied.matchOf
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier
