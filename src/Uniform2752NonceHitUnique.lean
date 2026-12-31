import SignLogPathCut2752

/-! A successful return cannot be seen twice. See ReaderHitUnique2752. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer Inputs callPC resultPC pathPC out lower Handoff revealSteps revealCycles
  advanceCost stepBound)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open TargetStages (stop successPC)
open TargetStages.Issue (Prefix observe Endpoint)
open Direct (inside)
variable {l : Layer} {s t u v : MachineState} {h : Hash} {i j n c : ℕ}

def HitAt (h : Hash) (l : Layer) (s t : MachineState) (i : ℕ) : Prop :=
  Prefix image h (stop l) s t i ∧ t.pc = resultPC l ∧ t.getReg .x10 = 1 ∧
    ∃ r k a, Inputs l r k a t

private def hitCode : Layer → List (BitVec 32)
  | .ht2 => [0x00400313,0x00651463,0xedcff06f,0x00051463]
  | .ht1 => [0x00400313,0x00651463,0xd54ff06f,0x00051463]
  | .ht0 => [0x00400313,0x00651463,0xbf0ff06f,0x00051463]

private theorem hitLoaded (l : Layer) : CodeAt image (resultPC l) (hitCode l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem hitTaken (s : MachineState) (r : Reg) (ne : s.getReg .x10 ≠ s.getReg r) :
    ordinaryStep s (.base (.BNE .x10 r 8)) = some (s.setPC (s.pc+8)) := by
  rw [classify_sound (m := .branch .ne .x10 r 8) rfl, Micro.exec]
  simp only [CmpOp.eval,bne_iff_ne,if_pos ne]

private theorem shortHits (h : Hash) (pc : s.pc = resultPC l) (hit : s.getReg .x10 = 1) :
    Prefix image h (stop l) s (out s (callPC l + 8)) 1 ∧
    Prefix image h (stop l) s (out s (callPC l + 16)) 2 := by
  let u := out s (callPC l + 8)
  let v := out s (callPC l + 16)
  have code := hitLoaded l
  have first : fetch image s = some (.base (.ADDI .x6 .x0 4)) := by
    cases l <;> exact (CodeAt.fetch_at code 0 _ rfl s pc).trans rfl
  have load : ordinaryStep s (.base (.ADDI .x6 .x0 4)) = some u := by
    change some (out s (s.pc + 4)) = _
    rw [pc,resultPC,BitVec.add_assoc]
    rfl
  have test : fetch image u = some (.base (.BNE .x10 .x6 8)) := by
    cases l <;> exact (CodeAt.fetch_at code 1 _ rfl u rfl).trans rfl
  have skip : ordinaryStep u (.base (.BNE .x10 .x6 8)) = some v := by
    rw [hitTaken u .x6 (by change s.getReg .x10 ≠ 4; rw [hit]; decide)]
    cases l <;> rfl
  have a : ¬ TargetStages.stop l s := by
    unfold TargetStages.stop
    rw [pc]
    cases l <;> decide
  have b : ¬ TargetStages.stop l u := by
    unfold TargetStages.stop
    rw [show u.pc = callPC l + 8 from rfl]
    cases l <;> decide
  have one := Prefix.ordinary (h := h) a first load
  exact ⟨one,one.trans (.ordinary b test skip)⟩

variable {ins : Instruction}

private theorem hitAdvance {dest : Direct.Windows}
    (valid : revealWindows.all (Direct.valid (Direct.checked dest)))
    (here : inside revealWindows s.pc) (op : fetch Signer.image s = some ins)
    (step : ordinaryStep s ins = some t) : fetch image s = some ins ∧ inside dest t.pc := by
  obtain ⟨same,check⟩ := Direct.fetched valid here op
  refine ⟨same,?_⟩
  unfold Direct.checked at check
  split at check
  next e => exact absurd (isEcall_eq e) (ordinaryStep_ne_ecall step)
  next =>
    cases typ : classify ins with
    | none => simp [typ] at check
    | some m =>
      rw [typ] at check
      rw [classify_sound typ] at step
      exact Direct.move (m := m) check step

private theorem hitRemain (here : inside revealWindows s.pc) (past : inside interior s.pc)
    (run : Steps Signer.image s n c t) : inside interior t.pc := by
  induction run with
  | refl => exact past
  | step op step _ ih =>
    exact ih (hitAdvance reveal_valid here op step).2 (hitAdvance interior_valid here op step).2

private theorem awayResult (here : Inside s) (run : Steps Signer.image s n c t)
    (last : t.pc = successPC l) (m : ℕ) : (observe image h (stop l) m s).1.pc ≠ resultPC l := by
  induction run generalizing m with
  | refl =>
    have done : Endpoint image (stop l) _ := .inl (.inl last)
    rw [done.observe_eq]
    simp only [last]
    cases l <;> decide
  | @step s u t i n c op step rest ih =>
    rcases here with ⟨first,link⟩|rev
    · have go : ¬ stop l s := by
        rintro (e|e|e) <;> rw [e] at first <;> cases l <;> exact absurd first (by decide)
      obtain ⟨same,check⟩ := Direct.fetched validated first op
      cases m with
      | zero =>
        change s.pc ≠ _
        intro eq
        rw [eq] at first
        cases l <;> exact absurd first (by decide)
      | succ m =>
        change (observe image h (stop l) (m+1) s).1.pc ≠ _
        rw [Prefix.ordinary (h := h) go same step m]
        refine ih ?_ last m
        unfold checked at check
        cases typ : classify i with
        | none => simp [typ] at check
        | some a =>
          rw [typ] at check
          rw [classify_sound typ] at step
          exact move (m := a) link check step
    · have past := hitRemain (hitAdvance reveal_valid rev op step).2
        (hitAdvance interior_valid rev op step).2 rest
      exact absurd (Or.inl last) (avoid past l)

theorem hit_departed (hit : HitAt h l s t i) (n : ℕ) (pos : 0 < n) :
    (observe image h (stop l) n t).1.pc ≠ resultPC l := by
  obtain ⟨_,pc,one,r,k,pairs,a⟩ := hit
  obtain ⟨first,second⟩ := shortHits h pc one
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl|rfl|large
  · rw [first 0]
    change callPC l + 8 ≠ resultPC l
    cases l <;> decide
  · rw [second 0]
    change callPC l + 16 ≠ resultPC l
    cases l <;> decide
  · let m := n-3
    rw [show n = m+3 by unfold m; omega,(selected_both h pc one).2 m]
    let u := Attached.out t (pathPC l)
    have up : u.pc = Lower.entry (lower l) := by cases l <;> rfl
    have trail : Lower.Trail (lower l) r pairs u := ⟨a.trail.child,a.trail.other,a.trail.next⟩
    obtain ⟨v,j,c,run,cap,_,res,mid⟩ := Lower.to_reveal_framed up a.base a.bound a.row a.cursor a.room
      a.left a.right trail a.table
    have here : Inside u := start (by rw [up]; cases l <;> decide)
    have last : v.pc = successPC l := res.pc
    exact awayResult (h := h) here run last m

theorem HitAt.observed (hit : HitAt h l s t i) :
    (observe image h (stop l) i s).1 = t := by
  have eq := hit.1 0
  rw [Nat.zero_add] at eq
  exact congrArg Prod.fst eq

theorem HitAt.noLater (a : HitAt h l s t i) (b : HitAt h l s v j) (lt : i < j) : False := by
  have eq := a.1 (j-i)
  rw [Nat.sub_add_cancel lt.le] at eq
  have state : (observe image h (stop l) (j-i) t).1 = v :=
    (congrArg Prod.fst eq).symm.trans b.observed
  exact hit_departed a (j-i) (by omega) (by rw [state,b.2.1])

theorem hit_unique (a : HitAt h l s t i) (b : HitAt h l s v j) : i = j ∧ t = v := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (a.noLater b lt).elim
  · subst j
    exact ⟨rfl,a.observed.symm.trans b.observed⟩
  · exact (b.noLater a gt).elim

#print axioms hitLoaded
#print axioms hitTaken
#print axioms shortHits
#print axioms hitAdvance
#print axioms hitRemain
#print axioms awayResult
#print axioms HitAt
#print axioms hit_departed
#print axioms HitAt.observed
#print axioms HitAt.noLater
#print axioms hit_unique
end Alias29.U2752.SignerLog.Scan.PathWindow
