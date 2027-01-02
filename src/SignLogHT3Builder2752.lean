import SignLogHT3Clear2752
import LeafTreeRun

set_option maxRecDepth 20000
set_option maxHeartbeats 1900000
namespace Alias29.U2752.SignerLog.HT3Builder
open ShrincsGolfCandidate.M167_2832.Machine.Rv
section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
def base : Word := 0x5e04
def tailPC : Word := 0x6100

def body (p : Word) : Bool :=
  decide (base.toNat ≤ p.toNat ∧ p.toNat < tailPC.toNat + 100)

def helper (p : Word) : Bool :=
  decide (tailPC.toNat + 100 ≤ p.toNat ∧ p.toNat < tailPC.toNat + 284)

def follows (p q : Word) : Bool :=
  body q || (helper p && helper q)

def source : Src → Bool
  | .reg r => decide (r ≠ .x1)
  | _ => true

def allowed (p : Word) : Micro → Bool
  | .alu rd _ a b =>
      decide (rd ≠ .x1 ∧ rd ≠ .x31) && source a && source b && follows p (p+4)
  | .load _ rd rs _ => decide (rd ≠ .x1 ∧ rd ≠ .x31 ∧ rs ≠ .x1) && follows p (p+4)
  | .store _ a b _ => decide (a ≠ .x1 ∧ b ≠ .x1) && follows p (p+4)
  | .branch _ a b off =>
      decide (a ≠ .x1 ∧ b ≠ .x1) && follows p (p+off) && follows p (p+4)
  | .jal rd off =>
      (decide (rd = .x0) && follows p (p+off)) ||
      (decide (rd = .x31) && body ((p+4) &&& ~~~1#64) && helper (p+off))
  | .jalr rd rs off =>
      decide (rd = .x0 ∧ off = 0#64) && (decide (rs = .x1) || (decide (rs = .x31) && helper p))

def checked (p : Word) (i : Instruction) : Bool :=
  if isEcall i then follows p (p+4)
  else (classify i).any (allowed p)

def Inside (s : MachineState) : Prop :=
  body s.pc ∨ (helper s.pc ∧ body (s.getReg .x31 &&& ~~~1#64))

def Invariant (s : MachineState) : Prop :=
  s.getReg .x1 = 0 ∧ (s.pc = 0 ∨ Inside s)

private def scan (p : ℕ) : List (BitVec 32) → Bool
  | [] => true
  | w :: ws => (decodeInstruction w).any (checked (BitVec.ofNat 64 p)) && scan (p+4) ws

private def span := (tailPC.toNat + 284 - base.toNat) / 4

private theorem scanned :
    scan base.toNat ((Signer.image.code.drop (idx base)).take span) := by
  decide +kernel

variable {s : MachineState} {i : Instruction}

private theorem scan_at {xs : List (BitVec 32)} {p j : ℕ} {w : BitVec 32}
    (ok : scan p xs) (word : xs[j]? = some w) (dec : decodeInstruction w = some i) :
    checked (BitVec.ofNat 64 (p+4*j)) i := by
  induction xs generalizing p j with
  | nil => simp at word
  | cons x xs ih =>
    rw [scan, Bool.and_eq_true] at ok
    cases j with
    | zero =>
      have e : x = w := Option.some.inj word
      subst x
      simpa only [dec, Option.any_some, Nat.mul_zero, Nat.add_zero] using ok.1
    | succ j =>
      rw [show p + 4 * (j+1) = p+4 + 4*j by omega]
      exact ih ok.2 word

theorem Invariant.fetched (inv : Invariant s) (op : fetch Signer.image s = some i) :
    s.pc ≠ 0 ∧ Inside s ∧ checked s.pc i := by
  have old := op
  unfold fetch at old
  split at old
  next valid =>
    have nz : s.pc ≠ 0 := by intro e; rw [e] at valid; exact absurd valid.1 (by decide)
    have here := inv.2.resolve_left nz
    have low : 0x1000 ≤ base.toNat ∧ base.toNat % 4 = 0 := by decide
    have range : base.toNat ≤ s.pc.toNat ∧ s.pc.toNat < tailPC.toNat + 284 := by
      have sep : base.toNat ≤ tailPC.toNat := by decide
      simp only [Inside, body, helper, decide_eq_true_eq] at here
      omega
    let j := (s.pc.toNat - base.toNat) / 4
    have bound : j < span := by
      have align : tailPC.toNat % 4 = 0 := by decide
      unfold j span
      omega
    have index : idx base + j = idx s.pc := by unfold idx j; omega
    refine ⟨nz, here, ?_⟩
    cases code : Signer.image.code[(s.pc.toNat - 0x1000) / 4]? with
    | none => simp [code] at old
    | some w =>
      rw [code] at old
      have word : ((Signer.image.code.drop (idx base)).take span)[j]? = some w := by
        rw [List.getElem?_take_of_lt bound, List.getElem?_drop, index]
        exact code
      have ok := scan_at scanned word old
      rw [show base.toNat + 4*j = s.pc.toNat by unfold j; omega, BitVec.ofNat_toNat] at ok
      exact ok
  next => cases old
end
section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
variable {s t u : MachineState} {p r : Word}

def relink (r : Word) (s : MachineState) : MachineState :=
  (s.setReg .x1 r).setPC (if s.pc = 0 then r &&& ~~~1#64 else s.pc)

theorem Inside.active (inside : Inside s) (r : Word) :
    relink r s = s.setReg .x1 r := by
  have start : 0 < base.toNat := by decide
  have nz : s.pc ≠ 0 := by
    intro e
    simp only [Inside, e, body, helper, decide_eq_true_eq,
      show (0 : Word).toNat = 0 from rfl] at inside
    omega
  rw [relink, if_neg nz]
  rfl

private theorem Inside.called (inside : Inside s) (h : helper s.pc) :
    body (s.getReg .x31 &&& ~~~1#64) := by
  rcases inside with main | sub
  · simp only [body, helper, decide_eq_true_eq] at main h
    omega
  · exact sub.2

private theorem advance (inv : Invariant s) (here : Inside s) (r : Word)
    (go : follows s.pc p) (link : u.getReg .x1 = s.getReg .x1)
    (call : u.getReg .x31 = s.getReg .x31) :
    Invariant (u.setPC p) ∧ (u.setReg .x1 r).setPC p = relink r (u.setPC p) := by
  have dest : Inside (u.setPC p) := by
    rw [follows, Bool.or_eq_true, Bool.and_eq_true] at go
    rcases go with main | ⟨h, sub⟩
    · exact .inl main
    · exact .inr ⟨sub, by rw [MachineState.getReg_setPC, call]; exact here.called h⟩
  exact ⟨⟨by rw [MachineState.getReg_setPC, link, inv.1], .inr dest⟩, (dest.active r).symm⟩

private theorem write (inv : Invariant s) (here : Inside s) (r : Word)
    (go : follows s.pc p) {rd : Reg} (h1 : rd ≠ .x1) (h31 : rd ≠ .x31) (v : Word) :
    Invariant ((s.setReg rd v).setPC p) ∧
      ((s.setReg .x1 r).setReg rd v).setPC p = relink r ((s.setReg rd v).setPC p) := by
  have commute : (s.setReg .x1 r).setReg rd v = (s.setReg rd v).setReg .x1 r := by
    by_cases zero : rd = .x0
    · subst rd; rfl
    rw [setReg_of_ne _ _ zero, setReg_of_ne s _ zero]
    simp only [setReg_of_ne (r := .x1) _ _ (by decide)]
    apply MachineState.ext' <;> try rfl
    funext a
    by_cases e : a = rd
    · subst a; simp [h1]
    · simp [e]
  rw [commute]
  exact advance inv here r go (MachineState.getReg_setReg_ne s _ _ v h1)
    (MachineState.getReg_setReg_ne s _ _ v h31)

private theorem read_src (s : MachineState) (r : Word) {a : Src} (ha : source a) :
    a.eval (s.setReg .x1 r) = a.eval s := by
  cases a with
  | reg x =>
    simp only [source, decide_eq_true_eq] at ha
    exact MachineState.getReg_setReg_ne s _ _ r ha.symm
  | imm | pc => rfl

private theorem move (inv : Invariant s) (here : Inside s) (r : Word) {m : Micro}
    (ok : allowed s.pc m) (step : m.exec s = some t) :
    Invariant t ∧ m.exec (s.setReg .x1 r) = some (relink r t) := by
  cases m <;> simp only [allowed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok <;>
    simp only [Micro.exec, Option.some.injEq] at step ⊢
  case alu rd op a b =>
    obtain ⟨⟨⟨⟨h1,h31⟩,ha⟩,hb⟩,go⟩ := ok
    subst t
    rw [read_src s r ha, read_src s r hb]
    exact write inv here r go h1 h31 _
  case load k rd rs off =>
    obtain ⟨⟨h1,h31,hs⟩,go⟩ := ok
    rw [MachineState.getReg_setReg_ne s _ _ r hs.symm]
    split at step
    next valid =>
      rw [if_pos valid, Option.some.injEq]
      cases step
      have same (a : Word) : k.read (s.setReg .x1 r) a = k.read s a := by cases k <;> rfl
      rw [same]
      exact write inv here r go h1 h31 _
    next => cases step
  case store k a b off =>
    obtain ⟨⟨ha,hb⟩,go⟩ := ok
    rw [MachineState.getReg_setReg_ne s _ _ r ha.symm, MachineState.getReg_setReg_ne s _ _ r hb.symm]
    split at step
    next valid =>
      rw [if_pos valid, Option.some.injEq]
      cases step
      cases k <;> exact advance inv here r go rfl rfl
    next => cases step
  case branch op a b off =>
    obtain ⟨⟨⟨ha,hb⟩,yes⟩,no⟩ := ok
    subst t
    rw [MachineState.getReg_setReg_ne s _ _ r ha.symm, MachineState.getReg_setReg_ne s _ _ r hb.symm]
    split <;> first | exact advance inv here r yes rfl rfl | exact advance inv here r no rfl rfl
  case jal rd off =>
    subst t
    rcases ok with ⟨rfl,go⟩ | ⟨⟨rfl,ret⟩,sub⟩
    · exact advance inv here r go rfl rfl
    · have dest : Inside ((s.setReg .x31 (s.pc+4)).setPC (s.pc+off)) := .inr ⟨sub,ret⟩
      refine ⟨⟨inv.1, .inr dest⟩, ?_⟩
      rw [dest.active]
      apply MachineState.ext' <;> try rfl
      funext a; cases a <;> rfl
  case jalr rd rs off =>
    subst t
    obtain ⟨⟨rfl,rfl⟩,ret⟩ := ok
    rcases ret with rfl | ⟨rfl,sub⟩
    · rw [inv.1]
      exact ⟨⟨inv.1, .inl rfl⟩, by simp only [BitVec.add_zero]; rfl⟩
    · simp only [BitVec.add_zero]
      exact advance inv here r (by rw [follows, here.called sub]; rfl) rfl rfl

theorem Invariant.ordinary {i : Instruction} (inv : Invariant s) (r : Word)
    (op : fetch Signer.image s = some i) (step : ordinaryStep s i = some t) :
    Invariant t ∧ ordinaryStep (relink r s) i = some (relink r t) := by
    obtain ⟨_,here,ok⟩ := inv.fetched op
    unfold checked at ok
    split at ok
    next h => exact absurd (isEcall_eq h) (ordinaryStep_ne_ecall step)
    next =>
      cases typ : classify i with
      | none => simp [typ] at ok
      | some m =>
        rw [typ] at ok
        rw [classify_sound typ] at step
        obtain ⟨next,first⟩ := move inv here r (m := m) ok step
        rw [here.active]
        exact ⟨next,(classify_sound typ _).trans first⟩

theorem Invariant.hash (inv : Invariant s) (r : Word) (a : BitVec 256)
    (op : fetch Signer.image s = some (.base .ECALL))
    : Invariant (writeHash s a) ∧ writeHash (relink r s) a = relink r (writeHash s a) := by
  obtain ⟨_,here,ok⟩ := inv.fetched op
  have go : follows s.pc (s.pc+4) := ok
  have dest := advance (u := writeHash s a) inv here r go rfl rfl
  rw [here.active]
  exact ⟨dest.1,dest.2⟩
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3Clear (Within)
variable {s t : MachineState} {h : Hash} {k : Nat}

theorem Inside.region (a : Inside s) (r : Word) : HT3Clear.Inside (relink r s) := by
  rw [a.active]
  change 0x5808 ≤ s.pc.toNat ∧ s.pc.toNat < 0x621c
  have start : base.toNat = 0x5e04 := rfl
  have stop : tailPC.toNat = 0x6100 := rfl
  simp only [Inside,body,helper,decide_eq_true_eq] at a
  omega

private theorem prepend (a : HT3Clear.Inside s) (rest : Within h t k)
    (same : ∀ n, (evalWithAnswerFn h (Riscv.execute Signer.image (n+1) s)).state =
      (evalWithAnswerFn h (Riscv.execute Signer.image n t)).state) :
    Within h s (k+1) := by
  intro n hn
  cases n with
  | zero => rw [evaluated_execute_zero]; exact a
  | succ n => rw [same]; exact rest n (by omega)

theorem Invariant.within (inv : Invariant s) (r : Word)
    (live : (evalWithAnswerFn h (Riscv.execute Signer.image k s)).exit = .unfinished) :
    Within h (relink r s) k := by
  induction k generalizing s with
  | zero => intro n hn; omega
  | succ n ih =>
    rcases hf : fetch Signer.image s with _ | i
    · rw [evaluated_fetch_none h n hf] at live
      cases live
    have here := (inv.fetched hf).2.1
    have op : fetch Signer.image (relink r s) = some i := by rw [here.active]; exact hf
    rcases Classical.em (i = .base .ECALL) with e|ne
    · subst i
      by_cases ok : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true
      · rw [evaluated_hash_step h n hf ok.1 ok.2,Execution.charge_exit] at live
        obtain ⟨next,eq⟩ := inv.hash r (h (hashInput s)) hf
        refine prepend (here.region r) (ih next live) ?_
        intro j
        have mode : (relink r s).getReg .x5 = 0 := by rw [here.active]; exact ok.1
        have valid : hashArgumentsValid (relink r s) = true := by rw [here.active]; exact ok.2
        have input : hashInput (relink r s) = hashInput s := by rw [here.active] <;> rfl
        rw [evaluated_hash_step h j op mode valid,input,eq] <;> rfl
      by_cases halt : s.getReg .x5 = 1#64
      · rw [evaluated_halt h n hf halt] at live
        split at live <;> cases live
      by_cases mode : s.getReg .x5 = 0
      · have bad : hashArgumentsValid s = false := by
          cases e : hashArgumentsValid s
          · rfl
          · exact absurd ⟨mode,e⟩ ok
        rw [evaluated_ecall_rejected h n hf mode bad] at live
        cases live
      rw [evaluated_ecall_unsupported h n hf mode halt] at live
      cases live
    rcases hs : ordinaryStep s i with _ | t
    · rw [evaluated_ordinary_none h n hf ne hs] at live
      cases live
    rw [evaluated_ordinary_step h n hf hs,Execution.charge_exit] at live
    obtain ⟨next,step⟩ := inv.ordinary r hf hs
    refine prepend (here.region r) (ih next live) ?_
    intro j
    rw [evaluated_ordinary_step h j op step] <;> rfl

theorem within (h : Hash) (pc : s.pc = 0x5e04) (zero : s.getReg .x11 = 0) :
    Within h s 31165283 := by
  let a := s.setReg .x1 0
  have here : Inside a := .inl (by change body s.pc = true; rw [pc]; decide)
  have inv : Invariant a := ⟨rfl,.inr here⟩
  have start : relink (s.getReg .x1) a = s := by
    rw [here.active]
    apply MachineState.ext' <;> try rfl
    funext x
    cases x <;> rfl
  obtain ⟨t,path,_⟩ := LeafAll.tree (s := a) .sign pc zero rfl h
  have cut := path 0
  rw [Nat.zero_add,evaluated_execute_zero] at cut
  have live : (evalWithAnswerFn h (Riscv.execute Signer.image 31165283 a)).exit = .unfinished :=
    congrArg Execution.exit cut
  have stays := inv.within (s.getReg .x1) live
  rw [start] at stays
  exact stays

theorem tree {seed : BitVec 128} (pc : s.pc = 0x5e04) (zero : s.getReg .x11 = 0)
    (key : s.getMem 24 ++ s.getMem 16 = seed) (h : Hash) :
    ∃ t, (∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+31165283) s) =
      (evalWithAnswerFn h (Riscv.execute image fuel t)).charge 88986548 380723) ∧
      LeafAll.Returned .sign h seed s t := by
  obtain ⟨t,path,out⟩ := LeafAll.tree .sign pc zero key h
  exact ⟨t,HT3Clear.runs (within h pc zero) path,out⟩
end
#print axioms Invariant.fetched
end Alias29.U2752.SignerLog.HT3Builder
