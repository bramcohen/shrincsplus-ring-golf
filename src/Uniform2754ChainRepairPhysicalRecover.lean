import Uniform2754ChainRepairPhysicalColors
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account.Colors
open Rolling
variable {I : Type} [Fintype I] [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

def key (o : I → Operation) (p : I → Lane) :=
  (normal o p, used o p .b, used o p .c, waiting o p .a, waiting o p .c)

theorem idleEq : ∀ f : Bool, ∀ v w : Lane,Operation.idle.agrees v → Operation.idle.agrees w →
    Operation.idle.advances f v=Operation.idle.advances f w →
    (v=.a ↔ w=.a) → (v=.c ↔ w=.c) → v=w := by
  intro f v w; cases f <;> cases v <;> cases w <;> decide +kernel

theorem actedEq : ∀ v w : Lane, v≠.a → w≠.a →
    (v=.centered ↔ w=.centered) → (v=.b ↔ w=.b) → (v=.c ↔ w=.c) →
    ((v=.b ∨ v=.c ∨ v=.d) ↔ (w=.b ∨ w=.c ∨ w=.d)) → v=w := by
  intro v w; cases v <;> cases w <;> decide +kernel

theorem recover (x : usable o a last p) (k : usable o a last y)
    (e : markers o p=markers o y) (eq : key o p=key o y) : p=y := by
  simp only [key,Prod.mk.injEq] at eq
  obtain ⟨n,b,c,i,j⟩ := eq
  have link : links o p=links o y := by rw [←unionLinks,←unionLinks o y,e,n]
  funext u
  have h := x.1 u
  have g := k.1 u
  have ueq (A B : Finset I) (t : A=B) : u∈A ↔ u∈B := t ▸ Iff.rfl
  by_cases t : o u=.idle
  · have z := congrFun (x.2.trans k.2.symm) u
    simp only [shift,t] at h g z
    apply idleEq last _ _ h g z
    · simpa [waiting,t] using ueq _ _ i
    simpa [waiting,t] using ueq _ _ j
  apply actedEq _ _ (mt h.2 t) (mt g.2 t) (h.1.symm.trans g.1)
  · simpa [used,t] using ueq _ _ b
  · simpa [used,t] using ueq _ _ c
  simpa [classifyLink,t] using ueq _ _ link

theorem departed (x : usable o a last p) : normal o p ⊆ exits o := by
  intro i hi
  obtain ⟨h,g⟩ := mem_filter.mp hi
  obtain ⟨k,l⟩ := (classifyLink o p i).mp h
  refine mem_filter.mpr ⟨mem_univ _,k,g,Bool.eq_false_iff.mpr ?_⟩
  intro e
  have t := (x.1 i).1.mp e
  rw [t] at l; simp at l

theorem slotA (x : usable o a last p) : waiting o p .a ⊆ idleSlots o a .b := by
  intro i hi
  obtain ⟨h,g⟩ := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,h,?_⟩
  rw [←x.2,shift,h,g];rfl

theorem slotC (x : usable o a last p) : waiting o p .c ⊆ idleSlots o a .d := by
  intro i hi
  obtain ⟨h,g⟩ := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,h,?_⟩
  rw [←x.2,shift,h,g];rfl

#print axioms recover
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

