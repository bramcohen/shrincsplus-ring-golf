import ReaderPassingLower2752

/-! Trace through owner selection and the order-only last edge.
See ReaderPassingQueries2752. -/
namespace Alias29.U2752.Verifier
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Accepted)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open Descriptors (profileIndex)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {s t z : MachineState} {input : ShrincsGolf.Input size .verify}
  {a : Accepted} {w : Wire.Sig2752 (profileIndex a)} {h : Hash}

namespace OwnerRoot
theorem root_calls (h : Hash) (hp : s.pc = 7260) :
    ∃ t, Ready s t (h (query s)) ∧ PrefixCalls h image s t [query s] := by
  obtain ⟨u,start,r⟩ := prepare hp
  obtain ⟨v,finish,post⟩ := r.reply (h (hashInput u))
  obtain ⟨t,st,out⟩ := post.setup
  have call := hash_calls h r.op r.mode r.valid
  have run := (steps_calls h start).trans
    (call.trans ((steps_calls h finish).trans (steps_calls h st)))
  rw [r.exact] at out run
  exact ⟨t,out,run⟩

#print axioms root_calls
end OwnerRoot

namespace LoadedPath
open PathBudget (repeats start handoff Draw)
variable {k : Fin 4} {sig : Wire.Sig2752 k} {i : Fin 36}
  {dir : Word} {tree n : ℕ} {x : BitVec 128}

def climbCalls (h : Hash) (sig : Wire.Sig2752 k) (tree : ℕ) :
    ℕ → Fin 36 → Word → BitVec 128 → List Query
  | 0, _, _, _ => []
  | n+1, i, dir, x => query sig i dir tree x ::
      climbCalls h sig tree n (i+1) (dir >>> 1)
        (PathMerge.parent (h (query sig i dir tree x)))

theorem merge_calls (h : Hash) (a : NodeAt s i dir tree x) (r : Parent.Ready s sig i (n+1))
    (slot : i.val ≤ repeats k 0) :
    ∃ t, Parent.Done s t (h (query sig i dir tree x)) ∧
      PrefixCalls h image s t [query sig i dir tree x] := by
  have mask := masks k i slot
  obtain ⟨u, step, call, _⟩ := Parent.packet r.site r.entry (.inl mask)
  have height := (length k).2
  have tag : (s.getReg .x26).toNat = (6 : Fin 16).val * 2^8 + (0 : Fin 16).val * 2^12 := by
    rw [a.kind]
    rfl
  have index : (s.getReg .x22).toNat / 2 < 4096 := by
    rw [a.index]
    have := a.small
    omega
  have eq : hashInput u = query sig i dir tree x := by
    have packet := call.circuit 6 0 tag index (by rw [a.height]; omega)
    rw [a.position, a.index, a.height, pair_eq sig i a.index a.node] at packet
    exact packet
  have ask := hash_calls h call.op call.mode call.valid
  rw [eq] at ask
  obtain ⟨t, reply, done⟩ := Parent.resume r.site call (h (query sig i dir tree x))
  exact ⟨t,done,(steps_calls h step).trans (ask.trans (steps_calls h reply))⟩
theorem loop_calls (h : Hash) (a : NodeAt s i dir tree x) (r : Parent.Ready s sig i (n+1))
    (slots : i.val + (n+1) ≤ repeats k 0) :
    ∃ t, Parent.Complete s t sig i (n+1) ∧
      Sibling.current t = (climb h sig tree (n+1) i dir x).toNat ∧
      PrefixCalls h image s t (climbCalls h sig tree (n+1) i dir x) := by
  induction n generalizing i dir x s with
  | zero =>
    obtain ⟨t,d,run⟩ := merge_calls h a r (by omega)
    refine ⟨t,⟨d.toFrame, ?_, r.tab.keep d.toFrame, d.cursor r.ptr, ?_, d.index,
      ⟨_,d.node⟩, d.bound⟩, d.current, run⟩
    · rw [r.branch d, if_pos rfl]
    · exact BitVec.eq_of_toNat_eq (r.depth_after d)
  | succ n ih =>
    obtain ⟨t,d,first⟩ := merge_calls h a r (by omega)
    obtain ⟨same,next⟩ := r.repeat d
    have step := Parent.successor r.room
    obtain ⟨u,c,current,tail⟩ := ih (a.next d (by have := (length k).2; omega)) next
      (by rw [step]; omega)
    refine ⟨u,⟨d.toFrame.trans c.toFrame, ?_, c.tab, ?_, c.height, ?_, c.last, c.bound⟩,
      current, ?_⟩
    · rw [c.pc,same]
    · rw [c.ptr,step,Nat.add_assoc,Nat.add_comm 1]
    · rw [c.index,d.index,← BitVec.shiftRight_add,Nat.add_comm 1]
    · exact first.trans tail
theorem draw_calls (h : Hash) (pc : s.pc = 7464) (a : NodeAt s (start k 0) dir tree x)
    (r : Parent.Ready s sig (start k 0) (repeats k 0)) :
    let n := repeats k 0
    ∃ v, Draw sig 0 s v ∧ Order.PairAt v (ordered h sig tree dir x) ∧
      PrefixCalls h image s v (climbCalls h sig tree n (start k 0) dir x) := by
  let n := repeats k 0
  obtain ⟨t,c,current,run⟩ := loop_calls (n := PathBudget.rest k 0) h a r (by
    change 0+n ≤ n
    omega)
  obtain ⟨here,hand⟩ := c.owner pc (j := handoff k 0) rfl
  have mask := masks k (handoff k 0) (by change 0+n ≤ n; omega)
  obtain ⟨u,read,d⟩ := Order.read hand.entry hand.site (.inl mask)
  obtain ⟨v,setup,out⟩ := d.owner_draw here
  have index : t.getReg .x22 = dir >>> n := by rw [c.index, a.index]; rfl
  refine ⟨v,⟨t,t,c,hand,out⟩,?_,?_⟩
  · rw [pair_eq sig _ index current] at out
    exact out.toPairAt
  · simpa only [List.append_nil,repeats] using run.trans (steps_calls h (read.trans setup))

def ownerCalls (a : Accepted) (w : Wire.Sig2752 (profileIndex a)) (h : Hash) :=
  OwnerRoot.request (RootWords.payload a w h) ::
    climbCalls h w (OwnerRoot.location a).val (repeats (profileIndex a) 0)
      (start (profileIndex a) 0) (direction a) (PathMerge.parent (RootWords.answer a w h))

theorem owner_calls (p : RingWalk.AtOwner z s input a w h) :
    ∃ t, AtDraw z t input a w h ∧ PrefixCalls h image s t (ownerCalls a w h) := by
  obtain ⟨u,r,first⟩ := OwnerRoot.root_calls h p.pc
  rw [(RootWords.matches_root p).eq] at r first
  have entry := RootWords.retain p r
  obtain ⟨front,node⟩ := ready entry
  obtain ⟨t,d,pair,run⟩ := draw_calls h entry.pc node front
  exact ⟨t,retain entry d pair,first.trans run⟩

theorem through_draw {m : Message} (d : Reference.Decoded h m) (pk : PublicKey) :
    let inp : ShrincsGolf.Input size .verify := (m,pk,d.encode)
    let z := initialState images2752 .verify inp
    ∃ t, AtDraw z t inp d.digest d.fields h ∧ PrefixCalls h image z t
      (RingWalk.lowerCalls d ++ ownerCalls d.digest d.fields h) := by
  obtain ⟨s,p,first⟩ := RingWalk.through_owner d pk
  obtain ⟨t,out,more⟩ := owner_calls p
  exact ⟨t,out,first.trans more⟩

#print axioms merge_calls
#print axioms loop_calls
#print axioms draw_calls
#print axioms owner_calls
#print axioms through_draw
end LoadedPath
end Alias29.U2752.Verifier
