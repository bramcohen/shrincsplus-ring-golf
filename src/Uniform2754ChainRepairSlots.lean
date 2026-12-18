import Uniform2754ChainRepairOrigins
import Uniform2754HighSourceOrbitFirstRoleBeam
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
open PhysicalRanks Paired
variable {i : Fin n} {u t : ℕ} {b : Bucket n} {A : Finset (Fin n)} {v : DrawRanks n}
def sends (a w : Contacts.Path) (t lower tag : ℕ) :=
  lower < (Reentry.event a w t).bid lower tag

theorem sends_eq (u v : ℕ) : sends a w t u v ↔
    a.site (t+1) = Sibling w t ∨ step (a.site t) (!(a.dir t)) = Sibling w t ∧ u≤v := by
  rw [sends,Reentry.event,bidEq,Contacts.Path.follows,Sibling]
  split_ifs <;> simp_all

theorem covered_iff : covered (Event.path k x) (Event.path k ∘ b) (Wide.Repair.ranks b x) t ↔
    ∃ i,sends (Event.path k (b i)) (Event.path k x) t (Event.digits x t) (Event.digits (b i) t) := by
  simp_rw [sends_eq]
  exact exists_or.symm

def active (a : Fin n → Contacts.Path) (w : Contacts.Path) (s : ℕ) :=
  Wide.busy a w s
def heard (a : Fin n → Contacts.Path) (w : Contacts.Path) (v : DrawRanks n) (A : Finset (Fin n))
    (t : ℕ) := ∃ i∈A, sends (a i) w t (digit v.1 t) (digit (v.2 i) t)
def missed (a : Fin n → Contacts.Path) (w : Contacts.Path) (v : DrawRanks n) (A : Finset (Fin n))
    (s : ℕ) :=
  ([0,1,2,3] : List (Fin 4)).filter fun d => decide (¬heard a w v A (s+d.val))

theorem seenActive (l : s≤t) (g : t< s+4)
    (p : sends (Event.path k (b i)) (Event.path k x) t u B) :
    i ∈ Wide.Repair.direct k b x s := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro m
  have e := m.2 (t-s) (by omega)
  change Reentry.event (Event.path k (b i)) (Event.path k x) (s+(t-s))=.silent at e
  rw [Nat.add_sub_of_le l] at e
  rw [sends,e] at p
  exact (Nat.not_lt_zero _ p)

theorem gapsEq {a : Fin n → Contacts.Path}
    (m : B ≤ s) (d : sameLate (B/4) x.2 v.1)
    (hit : ∀ i∈Wide.Repair.direct k b x s,sameLate (B/4) (b i).2 (v.2 i) ∧
      ∀ t,s ≤ t → t< s+4 → Reentry.event (a i) w t=Reentry.event (Event.path k (b i)) (Event.path k x) t) :
    missed a w v (Wide.Repair.direct k b x s) s = Wide.Repair.gaps k b x s := by
  have test (t) (lo : s≤t) (hi : t< s+4) :
      heard a w v (Wide.Repair.direct k b x s) t ↔
        covered (Event.path k x) (Event.path k ∘ b) (Wide.Repair.ranks b x) t := by
    rw [covered_iff]
    have one (i) (h : i∈Wide.Repair.direct k b x s) :
        sends (a i) w t (digit v.1 t) (digit (v.2 i) t) ↔
        sends (Event.path k (b i)) (Event.path k x) t (Event.digits x t) (Event.digits (b i) t) := by
      rw [laterDigit d (m.trans lo),laterDigit (hit i h).1 (m.trans lo),sends,sends,(hit i h).2 _ lo hi]
    constructor
    · rintro ⟨i,h,p⟩
      exact ⟨i,(one i h).mp p⟩
    rintro ⟨i,p⟩
    have h := seenActive lo hi p
    exact ⟨i,h,(one i h).mpr p⟩
  unfold missed Wide.Repair.gaps Wide.Repair.missing Wide.deficit
  congr 1
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,test _ (by omega : s≤ s+i.val) (by omega)]
#print axioms gapsEq
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

