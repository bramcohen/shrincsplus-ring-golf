import Uniform2754TransportBottomDriverFiber
import Uniform2754TransportBottomDriverPlanEq
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550

variable {K A : Type} [Fintype K] [DecidableEq K] (w : Layout K) (a : K → Accepted)
    (u : Setup K A) (x : K × Coord → Label)

def Mids := {o : Output K // examined a o ∧ middle o}

def channelKey (i : Mids a) := (w.build a u).cell x (w.read i.val)

theorem channel_injective (hx : x ∈ box (w.build a u).excluded) :
    Function.Injective (w.channelKey a u x) := by
  intro i j he
  exact Subtype.ext (w.no_alias u (((w.build a u).clean x).mpr hx)
    i.property.1 j.property.1 (congrArg Fin.val he))

@[instance_reducible]
def indexed : Fintype (Mids a) :=
  Fintype.ofInjective _ (w.channel_injective a u _ (admitted _))

def retainedDraw (d : Fiber.Coins (Mids a)) (o : Output K) (l : Label) : Extra :=
  if e : examined a o ∧ middle o then extra (d (⟨o,e⟩,l)) else extra 0

set_option linter.constructorNameAsVariable false in
theorem channel_stable (hx : x ∈ box (w.build a u).excluded) (s : Finset Table)
    (outside : MeasurableOn (fun k => ¬LocalKey k) s) :
    Fiber.Stable (w.channelKey a u x) (w.part a u x ∩ s) := by
  intro T hT d hd
  simp only [mem_inter,part,mem_filter,mem_univ,true_and] at hT ⊢
  let k := w.channelKey a u x
  have same (r) : w.reducedAt a u x (Fiber.replace k T d) r = w.reducedAt a u x T r :=
    Fiber.reduced k (w.channel_injective a u x hx) T d hd _
  refine ⟨⟨fun j => (same _).trans (hT.1.1 j),?_⟩,?_⟩
  · intro r hr
    rw [same]
    exact hT.1.2 r hr
  · have e : ∀ i, ¬LocalKey i → T i = Fiber.replace k T d i := by
      intro i hi
      symm
      apply Fiber.off_key
      rintro ⟨j,rfl⟩
      exact hi (cell_local _ _ _)
    have h := outside T (Fiber.replace k T d) e
    exact h.mp hT.2

#print axioms channel_stable
end
end Uniform2754.Menu.Transport.QueueSite.Layout
