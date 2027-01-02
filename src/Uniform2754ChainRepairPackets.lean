import Uniform2754ChainRepairStage
import Uniform2754ChainRepairCarried
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Timing
variable {u : ℕ} {i : Fin n} {ys : OrderedOffers n} {b : Bucket n}

def phase (A D : Finset (Fin n)) (ys : OrderedOffers n) (i : Fin n) :=
  if i∈A ∪ marksOf ys.1 then 28 else if i∈D ∪ marksOf ys.2 then 32 else 36

def firstPart (B : ℕ) (k : Fin 3) (x : Ticket) (b : Bucket n) :=
  if B=28 then Wide.Repair.direct k b x 28 else ∅

theorem agrees {q z : ℕ} (fit : viable q z B k x b ys) (h : whenPaid k B x b ys i u) :
    stage B ys i u = phase (firstPart B k x b) (Wide.Repair.direct k b x 32) ys i := by
  have in28 : i∈firstPart B k x b ∪ marksOf ys.1 ↔ B=28 ∧ i∈paidHere k x b 28 ys.1 := by
    by_cases a : B=28
    · rw [firstPart,if_pos a,and_iff_right a];rfl
    have c := fit.2
    rw [if_neg a] at c
    simp [firstPart,c,a,marksOf]
  unfold phase stage
  rw [whenPaid] at h
  split at h
  · rename_i d
    rw [if_pos (in28.mpr d),if_pos (show B=28 ∧ (i∈marksOf ys.1 ∨ u<32) from
      ⟨d.1,(hereStage h).2⟩)]
  rename_i prior
  have absent (l : 32≤u) : ¬(B=28 ∧ (i∈marksOf ys.1 ∨ u<32)) := by
    rintro ⟨a,m|m⟩
    · exact prior ⟨a,mem_union.mpr (Or.inr m)⟩
    omega
  rw [if_neg (mt in28.mp prior)]
  change _ = if i∈paidHere k x b 32 ys.2 then 32 else 36
  split at h
  · rename_i d
    rw [if_neg (absent (hereStage h).1),if_pos (hereStage h).2,if_pos d]
  rename_i d
  have l : 36≤u := h.1
  have nm : i∉marksOf ys.2 := fun w => d (mem_union.mpr (Or.inr w))
  rw [if_neg (absent (by omega)),if_neg (not_or.mpr ⟨nm,not_lt.mpr l⟩),if_neg d]
end Timing
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins
structure Packet (n : ℕ) where
  ys : OrderedOffers n
  A : Finset (Fin n)
  D : Finset (Fin n)
  T : Finset (Fin n)
  site : Fin n → Site

namespace Packet
variable (p : Packet n)
def paths (r : Draw n) : Fin n → Contacts.Path := fun i => through (r.2 i) (p.site i)
def support := p.T ∪ (p.D ∪ marksOf p.ys.2) ∪ (p.A ∪ marksOf p.ys.1)
def projection (B : ℕ) (U : Finset (Fin n)) :=
  (p.ys,fun i => (if i∈U then Timing.phase p.A p.D p.ys i
    else Timing.stage B p.ys i B, p.site i))
def fee (q z B : ℕ) :=
  (if B=28 then Wide.Repair.quote 28 q z p.A.card p.ys.1 else 1) *
    Wide.Repair.quote 32 q z p.D.card p.ys.2

structure admissible (q z B : ℕ) (U : Finset (Fin n)) (v : DrawRanks n) (r : Draw n) : Prop where
  paid : U=p.support
  outside : ∀ i∉U,p.site i=backward (r.2 i) B (siteAt 0)
  first : if B=28 then block q z 28 v (p.paths r) (target B r) p.A p.ys.1 ∧
      central (p.paths r) (target B r) 32 p.A=central (p.paths r) (target B r) 32 p.D
    else p.A=∅ ∧ p.ys.1=[]
  second : block q z 32 v (p.paths r) (target B r) p.D p.ys.2
  next : central (p.paths r) (target B r) 36 p.D=central (p.paths r) (target B r) 36 p.T
  finish : ∃ L f,Finish (target B r) (p.paths r) v p.T L f

end Packet

variable {q z : ℕ} {U : Finset (Fin n)} {v : DrawRanks n} {r : Draw n}

theorem issue (l : B=28 ∨ B=32) {e : Plan.Key n}
    (h : Plan.realizedRow q z B k U v e) (a : score U e.2.1 r=1) :
    ∃ p : Packet n,p.admissible q z B U v r ∧ p.projection B U=roster B r e ∧
      p.fee q z B=Plan.ticketFee q z B U e := by
  have m : ∀ i t,(i,t)∈e.1.2.flatten → t.keeps 32 (wire B r e i) (target B r) := fun _ _ ht => marks32 l h a ht
  have m' (eq : B=28) : ∀ i t,(i,t)∈e.1.1.flatten → t.keeps 28 (wire B r e i) (target B r) := by
    subst B
    exact fun _ _ ht => marks28 h a ht
  have f := Plan.ticketEq l h
  obtain ⟨x,b,T,pin,_,fit,u,fee,t,y,ch,off⟩ := h
  let p : Packet n := ⟨e.1,Timing.firstPart B k x b,Wide.Repair.direct k b x 32,T,
    fun i => start B (r.2 i) (e.2.1.2 i)⟩
  have first := fit.2
  have ac := fun i hi => (ch i hi).2
  have second := mainCenters l fit (Or.inr rfl) u y ac a
  refine ⟨p,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [u,used,Packet.support]
    by_cases j : B=28
    · simp only [p,Timing.firstPart,if_pos j];rfl
    rw [if_neg j] at first
    simp only [p,Timing.firstPart,if_neg j,first,marksOf,List.flatten_nil,List.map_nil,
      List.toFinset_nil,union_empty,paidHere]
  · intro i m
    change start B _ (e.2.1.2 i)=_
    rw [off i m];rfl
  · split
    · rename_i j
      rw [if_pos j] at first
      have d := mainCenters (s:=28) l fit (Or.inl ⟨rfl,j⟩) u y ac a
      have pres : p.A=Wide.Repair.direct k b x 28 := by simp only [p,Timing.firstPart,if_pos j]
      rw [pres]
      exact ⟨verified (s:=28) l fit (Or.inl ⟨rfl,j⟩) u y t ch a first (m' j),
        d.2.trans second.1.symm⟩
    rename_i neq
    rw [if_neg neq] at first
    exact ⟨if_neg neq,first⟩
  · exact verified l fit (Or.inr rfl) u y t ch a fit.1 m
  · exact second.2.trans (endCenters l fit u pin y ac a).symm
  · exact terminal l fit u pin y t ch a
  · refine Prod.ext rfl ?_
    funext i
    refine Prod.ext ?_ rfl
    by_cases hi : i∈U
    · exact (if_pos hi).trans (Timing.agrees fit (ac i hi).1.1).symm
    simp only [Packet.projection,roster,if_neg hi,off i hi];rfl
  rw [←f,fee,shares,Packet.fee]
  by_cases j : B=28
  · rw [if_pos j] at first
    simp only [p,Timing.firstPart,if_pos j,fit.1.quoteEq,first.quoteEq]
  simp only [p,if_neg j,fit.1.quoteEq]
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
