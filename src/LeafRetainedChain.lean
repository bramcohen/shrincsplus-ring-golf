import LeafRetainedRound

/-! Include the final endpoint mark and join the consecutive chain
ranges for one leaf, preserving earlier values in both banks. -/

namespace Alias29.U2752.Retained
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1600000

variable {s u t : MachineState} {f d k n : Nat} {h : Hash}

theorem terminal_mark (ready : Ready .sign s f d (LeafMark.last d))
    (hf : f < 412) (hd : d < 22) (h : Hash) :
    ∃ t, Range h s t (LeafMark.index f d (LeafMark.last d)) (LeafMark.index f (d+1) 0) 15 := by
  obtain ⟨u,su,pc,_,regs,e⟩ := LeafMark.mark ready.pc hf hd le_rfl
    ready.step ready.stop ready.ptr
  rw [if_pos rfl] at pc
  obtain ⟨t,ut,_,_,_,_,_,_,mem⟩ := endpoint pc ((regs _ (by decide)).trans ready.digit)
    hd ((regs _ (by decide)).trans ready.ends)
  have a := save ready hf hd le_rfl (ordinary (h := h) su) e
  refine ⟨t,(a.trans (skip (ordinary ut) a.bound ?_)).cast rfl (next_chain f d) rfl⟩
  intro p hp
  have low := hp.1
  have x := endpoint_nat hd
  apply mem p
  · exact ne_of_apply_ne BitVec.toNat (by omega)
  · apply ne_of_apply_ne BitVec.toNat
    rw [BitVec.toNat_add, x, show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  · apply ne_of_apply_ne BitVec.toNat
    rw [BitVec.toNat_add, x, show (16 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega

theorem suffix (ready : Ready .sign s f d k) (hf : f < 412) (hd : d < 22)
    (h : Hash) (stop : k+n = LeafMark.last d) :
    ∃ t, Range h s t (LeafMark.index f d k) (LeafMark.index f (d+1) 0)
      (Fold.total (price d) k n + 15) := by
  induction n generalizing s k with
  | zero =>
    rw [Nat.add_zero] at stop
    subst k
    exact terminal_mark ready hf hd h
  | succ n ih =>
    obtain ⟨u,next,a⟩ := round ready hf hd (by omega) h
    obtain ⟨t,b⟩ := ih next (by omega)
    exact ⟨_,(a.trans b).cast rfl rfl (Nat.add_assoc _ _ _).symm⟩

theorem prices : ∀ i : Fin 22, Fold.total (price i.val) 0 (LeafMark.last i.val) + 15 =
    (chainPrice .sign i).1 := by
  decide +kernel

/-- The equal step count identifies the endpoint state with the state
already obtained by the full chain proof. -/
theorem chain (q : LeafAll.Chain .sign h s u f n d t) (hd : d < 22) (hf : f < 412) :
    Range h s u (LeafMark.index f d 0) (LeafMark.index f (d+1) 0)
      (22+46*n + LeafAll.instr .sign d) := by
  obtain ⟨v,saved⟩ := suffix q.ready hf hd h (Nat.zero_add _)
  have cost : Fold.total (price d) 0 (LeafMark.last d) + 15 = LeafAll.instr .sign d := by
    rw [LeafAll.instr, dif_pos hd]
    exact prices ⟨d,hd⟩
  rw [cost] at saved
  have body : Trace h t u (LeafAll.instr .sign d) := ⟨_,_,q.body⟩
  have eq := saved.trace.unique body
  subst v
  refine (skip (ordinary q.setupRun) (saved.ordered.trans saved.bound) ?_).trans saved
  intro a ha
  have low := ha.1
  exact q.setup.frame a (by unfold LeafPoly.OutsidePacket; omega)

theorem chains (path : LeafAll.Via .sign h f k d s t) (hf : f < 412)
    (stop : d+n = 22) :
    Range h s t (LeafMark.index f d 0) (945*(f+1))
      (LeafAll.chainSteps .sign k d n) := by
  induction path generalizing n with
  | endAt u =>
    have eq : n = 0 := by omega
    subst n
    rw [show LeafMark.index f 22 0 = 945*(f+1) by unfold LeafMark.index; omega]
    exact skip (Trace.refl _ _) (by omega) (fun _ _ => rfl)
  | @next d s u t v hd q rest ih =>
    cases n with
    | zero => omega
    | succ n =>
      have a := chain q hd hf
      exact (a.trans (ih (n := n) (by omega))).cast rfl rfl (by
        rw [LeafAll.chainSteps, LeafAll.chainSteps, Fold.total.eq_2, Nat.mul_succ]
        omega)

end Alias29.U2752.Retained
