import Uniform2754ChainRepairFinal
import Uniform2754ChainRepairQuote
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

namespace Plan
variable {U : Finset (Fin n)} {v : DrawRanks n} {e : Key n} {q z : ℕ}

def entries (U : Finset (Fin n)) (e : Key n) (ys : Wide.Repair.Offer (Fin n)) :=
  U.filter fun i => i∉marksOf ys ∧ (e.2.1.2 i).lag < 4

theorem realizes28 (h : realizedRow q z 28 k U v e) :
    ∃ (x : Ticket) (b : Bucket n),viable q z 28 k x b e.1 ∧
      entries U e e.1.1 = Wide.Repair.direct k b x 28 ∧
      e.2.2 = Wide.Repair.quote 28 q z (entries U e e.1.1).card e.1.1 *
        Wide.Repair.quote 32 q z (Wide.Repair.direct k b x 32).card e.1.2 := by
  obtain ⟨x,b,T,_,_,h,rfl,c,_,_,ch,_⟩ := h
  have init := h.2
  rw [if_pos rfl] at init
  refine ⟨x,b,h,?_⟩
  have act : entries (used 28 k x b T e.1) e e.1.1 = Wide.Repair.direct k b x 28 := by
    ext i
    rw [entries,mem_filter]
    have sub (m : i∈Wide.Repair.direct k b x 28) : 28=28 ∧ i∈paidHere k x b 28 e.1.1 :=
      ⟨rfl,mem_union.mpr (Or.inl m)⟩
    constructor
    · rintro ⟨m,d,f⟩
      have u := (ch i m).2.1.1
      rw [Timing.whenPaid] at u
      split at u
      · rename_i prior
        exact (mem_union.mp prior.2).resolve_right d
      split at u
      · rw [Timing.onTime] at u
        split at u
        · have low := u.1
          omega
        obtain ⟨t,_,l⟩ := u
        omega
      have low := u.1
      omega
    intro m
    have mem : i∈used 28 k x b T e.1 := by
      rw [used,if_pos rfl]
      exact mem_union.mpr (Or.inr (sub m).2)
    have u := (ch i mem).2.1.1
    rw [Timing.whenPaid,if_pos (sub m),Timing.onTime,if_pos m] at u
    have t := u.2.1
    exact ⟨mem,disjoint_left.mp init.shape.1 m,by omega⟩
  exact ⟨act,by rw [c,shares,if_pos rfl,act,init.quoteEq,h.1.quoteEq]⟩

theorem realizes32 (h : realizedRow q z 32 k U v e) :
    e.1.1=[] ∧ e.2.2 = Wide.Repair.quote 32 q z (entries U e e.1.2).card e.1.2 := by
  obtain ⟨x,b,T,_,_,h,rfl,c,_,_,ch,_⟩ := h
  have ne : (32:ℕ)≠28 := by decide
  have act : entries (used 32 k x b T e.1) e e.1.2 = Wide.Repair.direct k b x 32 := by
    ext i
    rw [entries,mem_filter]
    have sub (m : i∈Wide.Repair.direct k b x 32) : i∈paidHere k x b 32 e.1.2 :=
      mem_union.mpr (Or.inl m)
    constructor
    · rintro ⟨m,d,f⟩
      have u := (ch i m).2.1.1
      rw [Timing.whenPaid,if_neg (fun t => ne t.1)] at u
      split at u
      · rename_i prior
        exact (mem_union.mp prior).resolve_right d
      have low := u.1
      omega
    intro m
    have mem : i∈used 32 k x b T e.1 :=
      mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (sub m))))
    have u := (ch i mem).2.1.1
    rw [Timing.whenPaid,if_neg (fun t => ne t.1),if_pos (sub m),Timing.onTime,if_pos m] at u
    have t := u.2.1
    exact ⟨mem,disjoint_left.mp h.1.shape.1 m,by omega⟩
  exact ⟨by simpa only [ne,if_false] using h.2,by rw [c,shares,if_neg ne,one_mul,act,h.1.quoteEq]⟩
#print axioms realizes28
#print axioms realizes32
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
