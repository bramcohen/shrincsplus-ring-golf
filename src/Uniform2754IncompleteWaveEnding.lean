import Uniform2754IncompleteWaveUnpaid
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
open Terminal
variable {k : Fin 3} {r : Ticket} {b : Bucket n}

def seenMasks (r : Ticket) (b : Bucket n) (s : Finset (Fin n)) (w : ℕ) (h : w < 11) :
    MaskRow s := fun i => ⟨physicalMask w r (b i.val),by
      simp only [physicalMask,dif_pos h]
      exact _root_.Uniform2754.IncompleteLaw.cmpMask_lt _ _⟩

structure Ending (n : ℕ) where
  s : Finset (Fin n)
  e : Shape n
  x : Entry n
  y : Entry n

namespace Ending
variable (a : Ending n)

structure Realizes (k : Fin 3) (r : Ticket) (b : Bucket n) : Prop where
  nonempty : a.s.Nonempty
  forced : Forced k r b a.s
  bits : a.e.1 = readBits r 36 10
  contacts : ∀ i ∈ a.s, contact k 36 r (b i) (a.e.2 i)
  off : ∀ i ∉ a.s, a.e.2 i = ⟨0,0,[]⟩
  records : ∃ L : Lists 36 k r b a.s,
    WordWitness 36 k r b a.s 36 (seenMasks r b a.s 9 (by decide)) a.x.runs a.x.mask ∧
    WordWitness 36 k r b a.s 40 (seenMasks r b a.s 10 (by decide)) a.y.runs a.y.mask ∧
    a.x = (wordEntry L 36 a.x.mask a.x.runs false a.e).trim ∧
    a.y = (wordEntry L 40 a.y.mask a.y.runs false a.e).trim

theorem existsOfRegular (regular : Event.regular k b r) :
    ∃ a : Ending n, a.Realizes k r b := by
  obtain ⟨s,ne,ok,cs⟩ := forceIncoming regular
  obtain ⟨L⟩ := build ok.pass
  have pick (i : Fin n) : ∃ v : Role, (i ∈ s → contact k 36 r (b i) v) ∧
      (i ∉ s → v = ⟨0,0,[]⟩) := by
    by_cases hi : i ∈ s
    · obtain ⟨v,hv⟩ := cs i hi
      exact ⟨v,fun _ => hv.1,fun h => (h hi).elim⟩
    exact ⟨_,fun h => (hi h).elim,fun _ => rfl⟩
  choose v hv using pick
  let e : Shape n := (readBits r 36 10,v)
  obtain ⟨x,M,hx⟩ := wordWitness (k:=k) (w:=9) (B:=36) (r:=r) (b:=b)
    (m:=seenMasks r b s 9 (by decide)) (by decide) (by decide) (fun _ => rfl)
  obtain ⟨y,N,hy⟩ := wordWitness (k:=k) (w:=10) (B:=36) (r:=r) (b:=b)
    (m:=seenMasks r b s 10 (by decide)) (by decide) (by decide) (fun _ => rfl)
  exact ⟨⟨s,e,(wordEntry L 36 M x false e).trim,(wordEntry L 40 N y false e).trim⟩,
    ne,ok,rfl,fun i => (hv i).1,fun i => (hv i).2,L,hx,hy,rfl,rfl⟩

theorem Realizes.valid {a : Ending n} (h : a.Realizes k r b) (small : n ≤ 28) :
    let K := incoming k r b
    let S := a.s \ K
    a.x.valid 36 (readBits r 36 8) 36 false K S ∅ ∧
    a.y.valid 36 (readBits r 36 8) 40 false (a.x.next K) (a.x.remaining S) ∅ ∧
    a.y.remaining (a.x.remaining S) = newcomer k r b a.s ∧
    a.y.next (a.x.next K) = survivor k r b a.s := by
  obtain ⟨L,x,y,hx,hy⟩ := h.records
  obtain ⟨u,_,v,d,g⟩ := unpaid36 L small h.forced h.bits h.contacts x y
  dsimp only
  rw [hx,hy]
  exact ⟨u,v,d,g⟩

#print axioms existsOfRegular
#print axioms Realizes.valid
end Ending
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
