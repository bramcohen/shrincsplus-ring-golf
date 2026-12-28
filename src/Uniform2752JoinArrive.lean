import Uniform2752JoinEmit
import Uniform2752JoinRecord

/-! Before the batch phase the children may still be incomplete.
Only values of already delivered slots are needed for the HASH. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinReuse Uniform2752.JoinPairs Uniform2752.JoinPartner
open Uniform2752.JoinClean (pack pack_inj)
open Uniform2752.JoinPackets (Body)
open JoinRecover (Child PairAt)
open TopHash (Span)
open TopBatch (w)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000

structure Delivered (s : MachineState) (c : Child) (n : Nat) : Prop where
  low : 0x2060 ≤ c.start
  high : c.start+32*c.first.length ≤ 2^24
  aligned : c.start%8 = 0
  cells : ∀ i (hi : i < c.first.length), i < n →
    JoinWrite.At s (w (c.start+32*i)) (c.value c.first[i])

variable {s : MachineState} {l r c : Child} {a m n d i j : Nat} {x y : Word}

theorem Delivered.read (h : Delivered s c n) (hi : i < c.first.length)
    (used : i < n) (addr : x.toNat = c.ref c.first[i]) :
    Span x 16 ∧ JoinWrite.At s x (c.value c.first[i]) := by
  rw [ref c i hi] at addr
  obtain ⟨low,high,al,values⟩ := h
  have eq : x = w (c.start+32*i) := by rw [← addr];simp [w]
  exact ⟨⟨by omega,by change x.toNat+16 ≤ 2^24;omega,by omega⟩,
    by rw [eq];exact values i hi used⟩

def Loaded (s : MachineState) (b : Body) (x y : Word) :=
  Span x 16 ∧ Span y 16 ∧ ∃ u v, b = pack u v ∧ JoinWrite.At s x u ∧ JoinWrite.At s y v

theorem load (left : Delivered s l n) (right : Delivered s r d)
    (hi : i < l.first.length) (hj : j < r.first.length) (il : i < n) (jr : j < d)
    (pair : PairAt l r (body l r (i,j)) x y) : Loaded s (body l r (i,j)) x y := by
  simp only [body,atPair,get l i hi,get r j hj] at pair ⊢
  obtain ⟨u,hu,v,hv,e,px,py⟩ := pair
  have same := pack_inj _ _ _ _ e
  have eu := l.safe.clear _ (List.mem_append_left _ (List.getElem_mem hi)) u hu same.1
  have ev := r.safe.clear _ (List.mem_append_left _ (List.getElem_mem hj)) v hv same.2
  rw [← eu] at px
  rw [← ev] at py
  obtain ⟨lx,ax⟩ := left.read hi il px
  obtain ⟨ly,ay⟩ := right.read hj jr py
  exact ⟨lx,ly,_,_,rfl,ax,ay⟩

theorem loaded (left : Delivered s l ((a+2)/2)) (right : Delivered s r ((a+1)/2))
    (limit : j < width l.first.length r.first.length a)
    (pair : PairAt l r (body l r (entry a j)) x y) :
    Loaded s (body l r (entry a j)) x y := by
  unfold width at limit
  unfold entry at pair ⊢
  by_cases side : a%2 = 0
  · rw [if_pos side] at limit pair ⊢
    split at limit <;> try omega
    exact load left right (by omega) (by omega) (by omega) (by omega) pair
  · rw [if_neg side] at limit pair ⊢
    split at limit <;> try omega
    exact load left right (by omega) (by omega) (by omega) (by omega) pair

#print axioms loaded
end
end Alias29.U2752.JoinPick
