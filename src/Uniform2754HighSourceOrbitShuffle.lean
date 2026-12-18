import Uniform2754HighSourceOrbitCover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 2000000

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} {e : Weights}

def convertOrder (g h : Fin 6) := (shuffle h).trans (shuffle g).symm

theorem slotEq (g h : Fin 6) (i : Fin 3) :
    order g (convertOrder g h i)=order h i :=
  (shuffle g).apply_symm_apply (shuffle h i)

theorem bandEq (g h : Fin 6) (m : h ∈ orbit e g) (i : Fin 3) :
    band e (convertOrder g h i)=band e i := by
  have z := (mem_filter.mp m).2 (order h i)
  change band e (convertOrder g h i)=band e ((shuffle h).symm (shuffle h i)) at z
  simpa only [Equiv.symm_apply_apply] using z

variable (c : Choices s f k t lag e)

def symmetric :=
  ∀ (a : Fin c.count) (q : Equiv.Perm (Fin 3)), (∀ i,band e (q i)=band e i) →
    ∃ b, c.w a ≤ c.w b ∧ c.L b=c.L a ∘ q ∧
      ∀ y, c.A a y → c.A b (y ∘ q)

theorem orderedWitness (sym : symmetric c) (x : Bucket 3) (r : ℚ)
    (a : Fin c.count) (g : Fin 6) (pay : r ≤ c.w a)
    (ok : booked c.P (c.L a) (c.A a) g x) : funded c x r := by
  right
  refine ⟨g,?_⟩
  intro h u
  obtain ⟨b,w,l,z⟩ := sym a (convertOrder g h) (bandEq g h u)
  refine ⟨b,pay.trans w,?_⟩
  rw [l]
  constructor
  · intro i
    simpa only [Function.comp_apply,slotEq] using ok.1 (convertOrder g h i)
  · simpa only [Function.comp_def,slotEq] using z _ ok.2
#print axioms orderedWitness
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
