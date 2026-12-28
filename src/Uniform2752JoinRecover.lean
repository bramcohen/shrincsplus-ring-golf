import Uniform2752JoinLookup
import Uniform2752JoinStore

/-! Identify the machine's reuse comparison with ordered body equality
in a single producer, using the two children's physical slot spaces. -/

namespace Alias29.U2752.JoinRecover
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets Uniform2752.JoinStore Uniform2752.JoinClean
open TopCombine JoinLookup
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

local instance bodyEq : DecidableEq Body := Classical.typeDecidableEq _

structure Child where
  start : Nat
  first : List Body
  batch : List Body
  value : Body → Value
  safe : Safe value first batch

private def pos {X : Type} [DecidableEq X] (A B : List X) (x : X) := (cells A B).idxOf x

def Child.ref (c : Child) (x : Body) :=
  c.start + 32 * pos c.first c.batch x

def PairAt (l r : Child) (x : Body) (p q : Word) :=
  ∃ a ∈ l.first ++ l.batch, ∃ b ∈ r.first ++ r.batch,
    x = pack (l.value a) (r.value b) ∧ p.toNat = l.ref a ∧ q.toNat = r.ref b

variable {l r : Child} {x y : Body} {s : MachineState} {b : Word}

theorem pair_eq {p q u v : Word} (one : PairAt l r x p q) (two : PairAt l r y u v) :
    p = u ∧ q = v ↔ x = y := by
  obtain ⟨a,ha,c,hc,rfl,hp,hq⟩ := one
  obtain ⟨d,hd,e,he,rfl,hu,hv⟩ := two
  rw [reuse l.safe r.safe ha hd hc he]
  unfold Child.ref pos at hp hq hu hv
  constructor
  · rintro ⟨rfl,rfl⟩
    omega
  · rintro ⟨left,right⟩
    exact ⟨BitVec.eq_of_toNat_eq (by rw [hp,hu,left]),BitVec.eq_of_toNat_eq (by rw [hq,hv,right])⟩

variable {A U B : List Body} {value : Body → Value}

/-- The next OUT address is determined before the lookup. A miss
requires a new allocation and its full value is absent from the store. -/
theorem step (site : LowerSeek.Site b) (pc : s.pc = addrAt true (base b) 332)
    (nonroot : s.getReg .x4 ≠ s.getReg .x6) (room : Room s)
    (safe : Safe value A B) (pre : U ++ [x] <+: B)
    (space : span (start s) (32*A.length))
    (last : (read s (s.getReg .x4 + 44)).toNat = (start s).toNat + 32*A.length)
    (stored : ∀ i (hi : i < A.length), PairAt l r A[i]
      (read s (old s i + 16)) (read s (old s i + 20)))
    (pair : PairAt l r x (s.getReg .x17) (s.getReg .x18)) :
    refs A (U ++ [x]) = refs A U ++ [nextRef A U x] ∧
    ∃ t cycles, Steps Signer.image s cycles cycles t ∧ cycles ≤ 7*A.length+8 ∧
      RegsPreserved [.x8,.x9,.x13] s t ∧
      ((x ∉ A ∧ t.pc = base b ∧ t.mem = s.mem ∧
        nextRef A U x = (cells A U).length ∧ cells A (U ++ [x]) = cells A U ++ [x] ∧
        value x ∉ (cells A U).map value) ∨
       (x ∈ A ∧ Saved s t (old s (nextRef A U x)) ∧ cells A (U ++ [x]) = cells A U ∧
         t.pc = addrAt true (base b) (if moreSpace s then 324 else 351))) := by
  obtain ⟨update,cases⟩ := safe.step pre
  obtain ⟨t,c,path,cost,keep,res⟩ := lookup site pc nonroot room A x
    (List.Nodup.of_map value safe.first) space last (fun i hi => pair_eq (stored i hi) pair)
  refine ⟨update,t,c,path,cost,keep,?_⟩
  rcases res with ⟨miss,here,mem⟩ | ⟨hit,w,here⟩
  · have fresh := cases.resolve_left (fun e => miss e.1)
    exact Or.inl ⟨miss,here,mem,if_neg miss,fresh.2⟩
  · have reused := cases.resolve_right (fun e => e.1 hit)
    exact Or.inr ⟨hit,by rwa [nextRef,if_pos hit],reused.2,here⟩

#print axioms pair_eq
#print axioms step
end
end Alias29.U2752.JoinRecover
