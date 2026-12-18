import Uniform2754HighSourceOrbitFirstRoleRankRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {j B : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}

def contact (k : Fin 3) (B : ℕ) (r x : Ticket) (v : Role) :=
  allowed B v ∧ visit k B ⟨(Event.path k r).site B,false⟩ v x

def firstContact (k : Fin 3) (B : ℕ) (r x : Ticket) (v : Role) :=
  contact k B r x v ∧ (∀ w,contact k B r x w → v.lag ≤ w.lag) ∧
    ∀ w,contact k B r x w → v.lag=w.lag → v.offset.natAbs ≤ w.offset.natAbs

theorem chooseFirst {v : Role} (h : contact k B r x v) :
    ∃ w,firstContact k B r x w := by
  have a : ∃ u : ℕ,∃ w,contact k B r x w ∧ w.lag=u := ⟨_,v,h,rfl⟩
  have b : ∃ c : ℕ,∃ w,contact k B r x w ∧ w.lag=Nat.find a ∧ w.offset.natAbs=c := by
    obtain ⟨w,e,z⟩ := Nat.find_spec a
    exact ⟨_,w,e,z,rfl⟩
  obtain ⟨w,e,hv,f⟩ := Nat.find_spec b
  refine ⟨w,e,?_,?_⟩
  · intro u m
    rw [hv]
    exact Nat.find_min' a ⟨u,m,rfl⟩
  intro u m eq
  rw [f]
  exact Nat.find_min' b ⟨u,m,eq.symm.trans hv,rfl⟩

theorem turnUnique {x : Ticket} {a b : List Bool} (l : a.length=b.length)
    (ha : turns x j a) (hb : turns x j b) : a=b := by
  induction a generalizing j b with
  | nil => cases b <;> simp_all
  | cons u as ih =>
    cases b with
    | nil => simp at l
    | cons v bs =>
      rw [turns] at ha hb
      exact congr (congrArg List.cons (ha.1.symm.trans hb.1))
        (ih (by simpa using l) ha.2 hb.2)

theorem sameFirst {v w : Role} (h : firstContact k B r x v)
    (m : firstContact k B r x w) : v=w := by
  have l := le_antisymm (h.2.1 w m.1) (m.2.1 v h.1)
  have q := le_antisymm (h.2.2 w m.1 l) (m.2.2 v h.1 l.symm)
  have vo : 0≤v.offset := by
    rcases h.1.1.2.2 with a|a <;> omega
  have wo : 0≤w.offset := by
    rcases m.1.1.2.2 with a|a <;> omega
  have c : v.offset=w.offset := by omega
  have eq : v.bits.length=w.bits.length := by
    have a := h.1.1.2.1
    have b := m.1.1.2.1
    omega
  have z := h.1.2.2
  rw [l] at z
  have u := turnUnique eq z m.1.2.2
  cases v; cases w; congr

namespace Plan
variable (d : Plan n k r j i y xs)
def ordered (s : Finset Spot) (B : ℕ) (x : Ticket) (b : Bucket n)
    (c : Chart n k (j+1) (j+12) B) :=
  d.actual s B x b c ∧ ∀ i∈c.S,firstContact k B x (b i) (c.v i)

theorem firstPrint (s : Finset Spot) (B : ℕ) (x : Ticket) (b : Bucket n)
    (u : d.applied s B x b) : ∃ c,d.ordered s B x b c := by
  obtain ⟨S,v,a,e⟩ := d.extract u.1 u.2.2
  have pick (i : Fin n) : ∃ w,i∈S → firstContact k B x (b i) w := by
    by_cases h : i∈S
    · obtain ⟨w,m⟩ := chooseFirst (e.2.2.1 i h)
      exact ⟨w,fun _ => m⟩
    exact ⟨v i,fun p => False.elim (h p)⟩
  choose w g using pick
  have t : d.ready B x b S w a := ⟨e.1,e.2.1,fun i h => (g i h).1,e.2.2.2⟩
  refine ⟨d.make u.1 u.2.1 t,⟨fun _ stop => d.emitted u.1 u.2.1 t u.2.2 stop,
    u.1,u.2.1,S,w,a,t,rfl⟩,?_⟩
  intro i h
  change i∈S at h
  simpa only [make,if_pos h] using g i h

def ledger (s : Finset Spot) (B : ℕ) :=
  (BatchPlan.compact (d.applied s B) (d.ordered s B) (d.firstPrint s B)).choose

theorem listed (c : Chart n k (j+1) (j+12) B) (h : c ∈ d.ledger s B) :
    ∃ x b,d.applied s B x b ∧ d.ordered s B x b c :=
  (BatchPlan.compact (d.applied s B) (d.ordered s B) (d.firstPrint s B)).choose_spec.2 c h

#print axioms sameFirst
#print axioms listed
end Plan
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
