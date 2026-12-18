import Uniform2754ChainRepairFlatten
import Uniform2754ChainRepairBound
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


namespace Coins
structure Roles (n : ℕ) where
  ys : OrderedOffers n
  A : Finset (Fin n)
  D : Finset (Fin n)
  T : Finset (Fin n)

namespace Roles
variable (c : Roles n)

def support := c.T ∪ (c.D ∪ marksOf c.ys.2) ∪ (c.A ∪ marksOf c.ys.1)
def fee (q z B : ℕ) :=
  (if B=28 then Wide.Repair.quote 28 q z c.A.card c.ys.1 else 1) *
    Wide.Repair.quote 32 q z c.D.card c.ys.2

structure Tests (q z B : ℕ) (v : DrawRanks n) (w : Contacts.Path) (a : Fin n → Contacts.Path) : Prop where
  first : if B=28 then block q z 28 v a w c.A c.ys.1 ∧ central a w 32 c.A=central a w 32 c.D
    else c.A=∅ ∧ c.ys.1=[]
  second : block q z 32 v a w c.D c.ys.2
  next : central a w 36 c.D=central a w 36 c.T
  finish : ∃ L f,Finish w a v c.T L f
end Roles

def pool (B : ℕ) (U : Finset (Fin n)) (i : Fin n) : Finset Seed :=
  if i∈U then univ else univ.filter fun s => s.1=backward s.2 B (siteAt 0)

def goal (B : ℕ) (t : Tape) := through t (backward t B (siteAt 0))
abbrev Trial (n : ℕ) := Roles n × (Fin n → Seed)

def packTrial (x : Fin n → Tape) (p : Packet n) : Trial n :=
    (⟨p.ys,p.A,p.D,p.T⟩,fun i => (p.site i,x i))

theorem trialInj (x y : Fin n → Tape) (a b : Packet n) (h : packTrial x a = packTrial y b) :
    x=y ∧ a=b := by
  obtain ⟨u,v⟩ := Prod.mk.inj h
  have z := congrArg (fun f : Fin n → Seed => fun i => (f i).2) v
  have w := congrArg (fun f : Fin n → Seed => fun i => (f i).1) v
  refine ⟨z,?_⟩
  cases a; cases b
  simp only [Roles.mk.injEq] at u
  obtain ⟨rfl,rfl,rfl,rfl⟩ := u
  exact congrArg (Packet.mk _ _ _ _) w

def acceptable (q z B : ℕ) (U : Finset (Fin n)) (v : DrawRanks n) (t : Tape) (d : Trial n) :=
  d.1.support=U ∧ d.2 ∈ Fintype.piFinset (pool B U) ∧ d.1.Tests q z B v (goal B t) (play ∘ d.2)

theorem inPool {Y : Type} [Fintype Y] {u : Y} {P : Prop} [Decidable P] {f : Y → Prop} [DecidablePred f]
    (h : ¬P → f u) : u ∈ (if P then univ else univ.filter f) := by
  split
  · exact mem_univ _
  · exact mem_filter.mpr ⟨mem_univ _,h (by assumption)⟩

theorem acceptable_pack {q z : ℕ} {U : Finset (Fin n)} {v : DrawRanks n} {t : Tape}
    {x : Fin n → Tape} {p : Packet n} (h : p.admissible q z B U v (t,x)) :
    acceptable q z B U v t (packTrial x p) := by
  refine ⟨h.paid.symm,Fintype.mem_piFinset.mpr ?_,h.first,h.second,h.next,h.finish⟩
  intro i
  unfold pool
  exact inPool (u:=(packTrial x p).2 i) (fun hi => h.outside i hi)
#print axioms acceptable_pack
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

