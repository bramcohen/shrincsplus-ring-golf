import SignLogA5ChainSplit2752

/-! Each owner chain on the installed signer, with a permitted trace and mark.
See SignLogA5MenuChain2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Wire
open Signer.MenuChain
open Uniform2752.Digest (Place)
open Issue (ownerStop)
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3400000

variable {s t : MachineState} {hdr dest : Word} {base nonce d n : ℕ} {x : Triple} {p : Place}

private theorem placed : CodeAt image 28712 Signer.MenuChain.code := newCode.1

noncomputable def remaining (q : Hash) (hdr : Word) (base : ℕ) : ℕ → Triple → List Query
  | 0, _ => []
  | n+1, x => query hdr (serial base n) x zero ::
      remaining q hdr base n (absorb q hdr (serial base n) x zero)

noncomputable def requests (q : Hash) (s : MachineState) (hdr : Word) (base nonce : ℕ) :=
  query hdr (pairTag base nonce) (load s (s.getReg .x6)) (load s (s.getReg .x7)) ::
    remaining q hdr base 7 (initial q s hdr base nonce)

theorem first (q : Hash) (h : Signer.MenuChain.Ready s hdr base d nonce dest)
    (tag : Header p hdr) :
    ∃ u, Listed p q s u 44
      [query hdr (pairTag base nonce) (load s (s.getReg .x6)) (load s (s.getReg .x7))] ∧
      AtDegree u hdr dest base d 7 (initial q s hdr base nonce) ∧
      Scratch s u ∧ RegsPreserved clobbered s u := by
  obtain ⟨u,path,now,mem,regs⟩ := start q h
  obtain ⟨t,prep,pc,data,_⟩ := pair h
  refine ⟨u,replay (k := 12) path prep
    ((CodeAt.fetch_at code_at 31 _ rfl t pc).trans decode_ecall)
    ((CodeAt.fetch_at placed 31 _ rfl t pc).trans decode_ecall)
    data tag ?_ ?_ ?_ rfl ?_ ?_,now,mem,regs⟩
  · rw [h.pc]; decide +kernel
  · rw [pc]; decide
  · unfold ownerStop; rw [pc]; decide
  · rw [pc]; decide +kernel
  · rw [now.pc]; decide

theorem unaryStep (q : Hash) (h : AtDegree s hdr dest base d (n+1) x)
    (chk : Checked s t hdr dest d (n+1) x) (tag : Header p hdr) :
    ∃ u, Listed p q t u 25 [query hdr (serial base n) x zero] ∧
      AtDegree u hdr dest base d n (absorb q hdr (serial base n) x zero) ∧
      Scratch t u ∧ RegsPreserved smallRegs t u := by
  have pc : t.pc = 28888 := chk.pc
  have now : Current t x := ⟨(chk.regs _).trans h.cur.lo,(chk.regs _).trans h.cur.mid,
    (chk.regs _).trans h.cur.hi⟩
  have delta : t.getReg .x28 + (-256#64) = serial base n := by
    rw [chk.regs,h.pos,serial,Nat.mul_succ,← Nat.add_assoc,w,BitVec.ofNat_add (base+256*n) 256,
      BitVec.add_assoc,show (256#64 : Word) + (-256#64) = 0#64 by decide]
    exact BitVec.add_zero _
  obtain ⟨v,prep,callpc,data,_⟩ := unary pc chk.ports now delta
  obtain ⟨u,path,atD,mem,regs⟩ := onward q h pc chk.ports chk.regs
  refine ⟨u,replay (k := 10) path prep
    ((CodeAt.fetch_at code_at 58 _ rfl v callpc).trans decode_ecall)
    ((CodeAt.fetch_at placed 58 _ rfl v callpc).trans decode_ecall)
    data tag ?_ ?_ ?_ rfl ?_ ?_,atD,mem,regs⟩
  · rw [pc]; decide +kernel
  · rw [callpc]; decide
  · unfold ownerStop; rw [callpc]; decide
  · rw [callpc]; decide +kernel
  · rw [atD.pc]; decide

private theorem check (q : Hash) (p : Place) (h : AtDegree s hdr dest base d n x) :
    ∃ t, Listed p q s t (2+extra d n) [] ∧ Checked s t hdr dest d n x := by
  obtain ⟨t,run,chk⟩ := degree h
  refine ⟨t,quiet p q run (m := 5) ?_ ?_ ?_,chk⟩
  · rw [h.pc]; decide +kernel
  · unfold extra; split <;> decide
  · rw [chk.pc]; split <;> decide

private theorem saved (p : Span dest 64) (sep : 0x2060 ≤ dest.toNat) (g : Scratch s t) :
    load t (dest+24) = load s (dest+24) := by
  have eq (i : Nat) (h : i ≤ 64) : t.getMem (dest+w i) = s.getMem (dest+w i) :=
    g _ (Or.inr (by rw [p.add h]; omega))
  simp only [load, BitVec.add_assoc]
  congr 1
  · exact eq 24 (by decide)
  · exact eq 32 (by decide)
  · exact eq 40 (by decide)

private theorem mark_price (d n : Nat) :
    extra d (n+1) + markCost d n = markCost d (n+1) := by
  unfold extra markCost
  split_ifs <;> omega

def Link (s : MachineState) := ¬ Direct.inside Issue.OwnerExit.windows (s.getReg .x1)

theorem tail (q : Hash) (tag : Header p hdr) (h : AtDegree s hdr dest base d n x)
    (link : Link s) :
    ∃ t, Listed p q s t (steps d n) (remaining q hdr base n x) ∧
      Done s t hdr dest ((walk q hdr base d n x).1,
        if d ≤ n then (walk q hdr base d n x).2 else load s (dest+24)) := by
  induction n generalizing s x with
  | zero =>
    obtain ⟨t,run,chk⟩ := check q p h
    obtain ⟨u,last,done⟩ := Signer.MenuChain.exit h chk
    have finish := quiet p q last (m := 5)
      (by rw [chk.pc]; decide +kernel) le_rfl (by rw [done.pc]; exact link)
    have time : 2+extra d 0 + 5 = steps d 0 := by
      unfold extra steps markCost
      split_ifs <;> omega
    refine ⟨u,?_,by simpa only [walk,Nat.le_zero] using done⟩
    rw [← time]
    exact run.trans finish
  | succ n ih =>
    obtain ⟨v,save,chk⟩ := check q p h
    obtain ⟨b,call,cur,scratch,kept⟩ := unaryStep q h chk tag
    have regs : RegsPreserved smallRegs s b := fun r he => (kept r he).trans (chk.regs r)
    have back : Link b := by unfold Link; rw [regs .x1 (by decide)]; exact link
    obtain ⟨t,rest,done⟩ := ih cur back
    have stored := (saved h.record h.apart scratch).trans chk.mark
    have price := mark_price d n
    have same : b.getMem (dest+48) = s.getMem (dest+48) := by
      have out : (dest+48).toNat = dest.toNat+48 := h.record.add (k := 48) (by decide)
      have hi := h.apart
      exact (scratch _ (Or.inr (by omega))).trans (chk.frame _ (by omega))
    refine ⟨t,?_,done.pc.trans (regs _ (by decide)),done.ports,
      regs.trans done.regs (by decide) (fun _ h => h),?_,done.links.trans same,done.flag,done.root,?_⟩
    · rw [show steps d (n+1) = 2+extra d (n+1)+25+steps d n by unfold steps; omega]
      exact (save.trans call).trans rest
    · intro z out away
      exact (done.frame z out away).trans ((scratch z out).trans (chk.frame z (by omega)))
    · rw [done.mark,stored,walk]
      simp only
      split_ifs <;> first | rfl | omega

theorem runListed (q : Hash) (h : Signer.MenuChain.Ready s hdr base d nonce dest)
    (tag : Header p hdr) (link : Link s) :
    ∃ t, Listed p q s t 243 (requests q s hdr base nonce) ∧ Done s t hdr dest (spec q s hdr base d nonce) := by
  obtain ⟨u,front,input,scratch,kept⟩ := first q h tag
  have back : Link u := by unfold Link; rw [kept .x1 (by decide)]; exact link
  obtain ⟨t,rest,done⟩ := tail q tag input back
  rw [if_pos h.degree] at done
  have out : (dest+48).toNat = dest.toNat+48 := h.record.add (k := 48) (by decide)
  refine ⟨t,?_,done.pc.trans (kept _ (by decide)),done.ports,
    kept.trans done.regs (fun _ h => h) (fun _ h => h),?_,
    done.links.trans (scratch _ (Or.inr (by have := h.apart; omega))),done.flag,done.root,done.mark⟩
  · have path := front.trans rest
    rw [steps,markCost,if_pos h.degree] at path
    exact path
  · intro z outside away
    exact (done.frame z outside away).trans (scratch z outside)

theorem run (q : Hash) (h : Signer.MenuChain.Ready s hdr base d nonce dest)
    (tag : Header p hdr) (link : Link s) :
    ∃ t, good q ownerStop (.leaf p) s t 243 ∧ Done s t hdr dest (spec q s hdr base d nonce) := by
  obtain ⟨t,run,done⟩ := runListed q h tag link
  exact ⟨t,run.goodPath,done⟩

theorem sameSpec (q : Hash) (hdr : Word) (base d nonce : ℕ)
    (l : load t (t.getReg .x6) = load s (s.getReg .x6))
    (r : load t (t.getReg .x7) = load s (s.getReg .x7)) :
    spec q t hdr base d nonce = spec q s hdr base d nonce := by
  rw [spec,spec,l,r]

/-- Capture affects only the mark. See R9aMenu2752.md. -/
theorem walkRoot (q : Hash) (hdr : Word) (base d e n : ℕ) (x : Triple) :
    (walk q hdr base e n x).1 = (walk q hdr base d n x).1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [walk]
    exact ih _

theorem sameRoot (q : Hash) (hdr : Word) (base d e nonce : ℕ)
    (l : load t (t.getReg .x6) = load s (s.getReg .x6))
    (r : load t (t.getReg .x7) = load s (s.getReg .x7)) :
    (spec q t hdr base e nonce).1 = (spec q s hdr base d nonce).1 := by
  rw [sameSpec q hdr base e nonce l r]
  exact walkRoot q hdr base d e 7 (initial q s hdr base nonce)

#print axioms walkRoot
#print axioms sameRoot
#print axioms first
#print axioms unaryStep
#print axioms tail
#print axioms check
#print axioms runListed
#print axioms run
#print axioms sameSpec
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain
