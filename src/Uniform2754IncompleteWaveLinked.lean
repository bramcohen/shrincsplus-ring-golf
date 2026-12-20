import Uniform2754IncompleteWaveLegCover
import Uniform2754IncompleteWaveFirstLeg
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
variable {k : Fin 3} {r : Ticket} {b : Bucket n} {a : Ending n} {l : Leg n}

structure Finishes (k : Fin 3) (r : Ticket) (b : Bucket n) (a : Ending n) (l : Leg n) : Prop where
  physical : l.Physical k r b 32
  ending : a.Realizes k r b
  live : l.c.I = incoming k r b
  young : l.c.X = ∅
  older : l.c.Z = a.s \ incoming k r b

theorem Finishes.endFits (h : Finishes k r b a l) (small : n ≤ 28) :
    l.EndFits (readBits r 36 8) a.x a.y := by
  have d := h.ending.valid small
  refine ⟨h.young,?_,?_⟩
  · rw [h.live,h.older]; exact d.1
  rw [h.live,h.older]; exact d.2.1

theorem Finishes.total (h : Finishes k r b a l) :
    l.early ∪ l.late = (l.u.owners ∪ l.z.names) ∪ a.s := by
  have inc := l.c.live
  rw [l.owners,h.live] at inc
  rw [l.total,l.owners,l.repairs,h.young,empty_union,h.older]
  ext i
  have imp : i ∈ incoming k r b → i ∈ l.u.owners := fun m => inc m
  simp only [mem_union,mem_sdiff]
  tauto

theorem cover32 (small : n ≤ 28) (reg : Event.regular k b r) (ha : a.Realizes k r b) :
    ∃ A : Finset (Leg n), (∀ l ∈ A, Finishes k r b a l) ∧
      1 ≤ ∑ l ∈ A, l.z.weight := by
  refine legCover small (Or.inr rfl : 32 = 28 ∨ 32 = 32) reg
    (penaltyAt 32 (a.s \ incoming k r b)) _ ?_
  intro u h z choice fit
  exact ⟨lastLeg (a:=a) h choice,rfl,⟨h,(lastValid h ha small choice).1,fit⟩,ha,rfl,rfl,rfl⟩

def Linked (k : Fin 3) (r : Ticket) (b : Bucket n) (a : Ending n) (t l : Leg n) :=
  t.Physical k r b 28 ∧ t.Links l ∧ Finishes k r b a l

theorem cover28 (small : n ≤ 28) (reg : Event.regular k b r) (ha : a.Realizes k r b) :
    ∃ A : Finset (Leg n × Leg n), (∀ z ∈ A, Linked k r b a z.1 z.2) ∧
      1 ≤ ∑ z ∈ A, z.1.z.weight * z.2.z.weight := by
  obtain ⟨A,hA,mass⟩ := cover32 small reg ha
  have pick (l : Leg n) : ∃ C : Finset (Leg n), l ∈ A →
      (∀ t ∈ C, Linked k r b a t l) ∧ 1 ≤ ∑ t ∈ C, t.z.weight := by
    by_cases m : l ∈ A
    · have hl := hA l m
      obtain ⟨C,v,le⟩ := legCover small (Or.inl rfl : 28 = 28 ∨ 28 = 32) reg
        (penaltyAt 28 l.late) (fun t => Linked k r b a t l) (by
          intro u h z choice fit
          obtain ⟨p,d⟩ := firstValid h hl.physical choice fit
          exact ⟨firstLeg h hl.physical choice fit,rfl,p,d,hl⟩)
      exact ⟨C,fun _ => ⟨v,le⟩⟩
    exact ⟨∅,fun h => (m h).elim⟩
  choose C hC using pick
  let pair : (Σ _ : Leg n, Leg n) → Leg n × Leg n := fun z => (z.2,z.1)
  have inj : Function.Injective pair := by
    rintro ⟨l,t⟩ ⟨m,u⟩ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl
  let _ : DecidableEq (Leg n × Leg n) := Classical.typeDecidableEq _
  refine ⟨(A.sigma C).image pair,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨m,u⟩ := mem_sigma.mp hi
    exact (hC _ m).1 _ u
  rw [sum_image inj.injOn,sum_sigma]
  refine mass.trans (sum_le_sum fun l hl => ?_)
  change l.z.weight ≤ ∑ t ∈ C l, t.z.weight * l.z.weight
  rw [←sum_mul]
  exact (one_mul _).symm.le.trans (mul_le_mul' (hC l hl).2 le_rfl)

#print axioms cover32
#print axioms cover28
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
