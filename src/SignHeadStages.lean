import SignSaltPath

/-! The row copy preserves the entire salt triple as well as all
previously revealed lower marks, layer nonces and carry words. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open PathWire (Span Prior SamePads profile owner ownerStart ownerRow)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {A : Word → Prop} {old d s t u entry : MachineState} {p : Place}
  {n b rest : Nat} {q : Hash} {a : BitVec 256} {mark : Mark} {l : Layer}
  {P : Projection} {st : St} {budget : Layer → Nat} {post : MachineState → Prop}

/-- Named header ranges that are untouched by a selected tree body
and by the subsequent ring setup. Neither includes the guard. -/
def HeadWord (x : Word) : Prop :=
  (0x70000 ≤ x.toNat ∧ x.toNat < 0x70018) ∨
    (0x70480 ≤ x.toNat ∧ x.toNat < 0x70d80)

def HeadFrame (s t : MachineState) := ∀ x, HeadWord x → t.getMem x = s.getMem x

theorem HeadFrame.trans (x : HeadFrame s t) (y : HeadFrame t u) : HeadFrame s u :=
  fun a ha => (y a ha).trans (x a ha)

theorem HeadFrame.salt (f : HeadFrame s t) : SameSalt s t :=
  ⟨f _ (.inl (by decide)), f _ (.inl (by decide))⟩

/-- A selected tree hands its real pair list to the path walk, which
in turn reveals a consecutive group of marks and advances the cursor. -/
structure Handed (l : Layer) (stage : PathWire.Stage p (lower l) s t) : Prop where
  before : HeadFrame s stage.first
  after : Handoff l (row p l) (cursor p l) stage.pairs stage.first t

theorem Handed.salt {stage : PathWire.Stage p (lower l) s t}
    (h : Handed l stage) : SameSalt s t := h.before.salt.trans (.lower h.after)

structure HeadTrail (pr : Prior p d s) : Prop where
  two : Handed .ht2 pr.two
  one : Handed .ht1 pr.one
  zero : Handed .ht0 pr.zero
  tail : HeadFrame pr.ring s

theorem HeadTrail.salt {pr : Prior p d s} (w : HeadTrail pr) : SameSalt d s :=
  ((((SameSalt.top pr.top).trans w.two.salt).trans w.one.salt).trans
    w.zero.salt).trans w.tail.salt

theorem HeadTrail.move {pr : Prior p d s} (w : HeadTrail pr)
    (span : Span s t) (frame : HeadFrame s t) :
    HeadTrail (pr.move span) :=
  ⟨w.two,w.one,w.zero,w.tail.trans frame⟩

def HeadCalls (h : Hash) (fee : Layer → Nat) (support : Word → Prop)
    (scan : MachineState) (place : Place) (left paid : Nat) :=
  ∀ {d l v}, Request support scan d place left paid l v →
    Piece image h (fun w => Report support place l v w ∧
      (w.getReg .x10 = 1 → Span v w ∧ HeadFrame v w)) v (fee l)

theorem HeadCalls.follow (calls : HeadCalls q budget A old p n b)
    (req : Request A old d p n b l s)
    (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A)
    (retry : ∀ t, Retry entry q mark P n b st p l t → post t)
    (hit : ∀ t, ∀ stage : PathWire.Stage p (lower l) s t, Handed l stage →
      Following A old d p n b l t → Piece image q post t rest) :
    Piece image q post s (budget l + rest) := by
  refine req.follow_selected (R := HeadFrame s) (calls req) live stable retry ?_
  exact fun t stage kept out => hit t stage ⟨kept,out⟩

end Alias29.U2752.Signer.Scan.Attached.Route
