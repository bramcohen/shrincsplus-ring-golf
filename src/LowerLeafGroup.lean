import LowerLeafGroupSpec
import LowerLeafBatch

/-! From a valid group head through the PRF, coefficient conversion,
all chains and output stores to the next group or the caller. -/

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1300000

variable {l : Layer} {h : Hash} {s t : MachineState} {tree : Word} {g : Nat}

def groupBound (l : Layer) (g : Nat) :=
  prfCycles l g + conversionCycles l g + (allowance l g * size l g + surcharge l)

structure Group (l : Layer) (h : Hash) (s t : MachineState) (g : Nat) (tree : Word) : Prop
    extends GroupFrame l s t g tree where
  trace : ∃ u, Exact h s u (prfSteps l g + conversionSteps l g)
    (prfCycles l g + conversionCycles l g) (calls l g) ∧ Kept s u ∧
    Batch l h (s.getMem 24 ++ s.getMem 16) tree g 0 u t

private theorem prepare_exact (h : Hash) (ready : Ready l s g tree) (hg : g < groups l) :
    ∃ t, Exact h s t (prfSteps l g + conversionSteps l g)
      (prfCycles l g + conversionCycles l g) (calls l g) ∧
      AtLeaf h l t (s.getMem 24 ++ s.getMem 16) tree g 0 ∧ Kept s t := by
  have sk : TreeLeaf.Seed s (s.getMem 24 ++ s.getMem 16) := TreeLeaf.Seed.of_words rfl
  obtain ⟨u,r,q,p⟩ := run_group_exact h ready hg sk
  obtain ⟨t,c,e,regs,frame,-⟩ := convert q
  have total := r.trans (Exact.steps c)
  refine ⟨t,total,e,(regs _ (by decide)).trans p.link,(regs _ (by decide)).trans p.stack,?_⟩
  intro z hz
  have b := hz.2.1
  unfold LeafPoly.OutsideAnswers at b
  exact (frame z hz.2).trans (p.frame z hz.1 (by unfold calls size; omega))

private theorem outside {p : Word} (safe : p.toNat < 0x2000 ∨ 0x6210 ≤ p.toNat) : OutsideGroup p := by
  unfold OutsideGroup LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers
  omega

theorem group_run_all (h : Hash) (ready : Ready l s g tree) (hg : g < groups l)
    (sp : s.getReg .x2 = 0x18d0) :
    ∃ t k c, Exact h s t k c (groupBlocks l g) ∧ c ≤ groupBound l g ∧ Group l h s t g tree := by
  obtain ⟨u,r,e,p⟩ := prepare_exact h ready hg
  have pos : 0 < size l g := by
    cases l <;> simp [groups,size,count] at * <;> omega
  obtain ⟨t,k,c,walk,price,q⟩ := leaves e pos (p.stack.trans sp) (size l g) (Nat.zero_add _)
  have run := r.trans walk
  refine ⟨t,_,_,run,?_,⟨(q.regs _ (by decide)).trans p.link,
    (q.regs _ (by decide)).trans p.stack,?_,?_,q.next_group,?_⟩,u,r,p,q⟩
  · have b : reserve l u g 0 ≤ surcharge l := by unfold reserve; split <;> omega
    unfold groupBound
    omega
  · intro a safe far bufSafe
    refine (q.frame a ?_ ?_ far (fun _ _ => bufSafe)).trans (p.frame _ (outside safe))
    · unfold awayPacket
      omega
    · unfold awayEnd
      omega
  · intro miss a lo hi
    change buf l ≤ a.toNat at lo
    have lim := buf_range l
    have choice := p.frame (chosen l) (outside (.inl (by cases l <;> decide)))
    have leafLimit := number hg
    refine (q.frame a ?_ ?_ ?_ ?_).trans (p.frame _ (outside (.inr (by omega))))
    · unfold awayPacket
      omega
    · unfold awayEnd
      omega
    · omega
    · rw [choice]
      intro h1 h2
      omega
  · intro done
    rw [q.exit done,p.link]

/-- The exact number of HASH blocks and the cycle ceiling including
one selected-leaf allowance. The seven entry instructions are separate. -/
theorem group_prices (l : Layer) (g : Nat) (hg : g < groups l) :
    (groupBlocks l g,groupBound l g) =
      if g+1 = groups l then
        match l with
        | .ht0 => (8913,1830671)
        | .ht1 => (7401,1576872)
        | .ht2 => (8913,1830672)
      else
        match l with
        | .ht0 => (13369,2929144)
        | .ht1 => (11101,2555253)
        | .ht2 => (13369,2929145) := by
  unfold groupBlocks groupBound prfCycles conversionCycles allowance
  unfold limbs digits calls capped
  by_cases done : g+1 = groups l
  · simp only [short done,if_pos done]
    cases l <;> rfl
  · simp only [full (l := l) (g := g) (by omega),if_neg done]
    cases l <;> rfl

end Alias29.U2752.LowerLeaf
