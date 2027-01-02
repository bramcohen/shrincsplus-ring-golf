import SignLogPackControl2752
import SignImage2752
import SignLogPackShift2752
import SignLogOwnerDispatch2752
import SignPackValid
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1600000

def pathPC (p : Word) : Bool := decide (
  (0x71a4 ≤ p.toNat ∧ p.toNat < 0x7244) ∨
  (0x725c ≤ p.toNat ∧ p.toNat < 0x72fc) ∨
  (0x7314 ≤ p.toNat ∧ p.toNat < 0x74ac))
def divPC (p : Word) : Bool := decide (0x151c ≤ p.toNat ∧ p.toNat < 0x1564)
def flow (p q : Word) : Bool := pathPC q || (divPC p && divPC q) || q == 0x136c

def Here (s : MachineState) : Prop :=
  pathPC s.pc = true ∨ (divPC s.pc = true ∧ pathPC (Pack.ret (s.getReg .x1)) = true)

def Next (s : MachineState) := Here s ∨ Pack.Safe s ∨ s.pc = 0x136c

def allowed (p : Word) : Micro → Bool
  | .alu rd .. | .load _ rd .. => (rd != .x1 || !divPC p) && flow p (p+4)
  | .store .. => flow p (p+4)
  | .branch _ _ _ off => flow p (p+4) && flow p (p+off)
  | .jal rd off =>
    (rd == .x0 && flow p (p+off)) ||
    (rd == .x1 && ((divPC (p+off) && pathPC (Pack.ret (p+4))) ||
      (p == 0x74a8 && p+off == 0x621c)))
  | .jalr rd rs off => rd == .x0 && rs == .x1 && off == 0 && divPC p

variable {s t : MachineState} {p : Word}

theorem Here.back (ok : Here s) (div : divPC s.pc = true) :
    pathPC (Pack.ret (s.getReg .x1)) = true := by
  rcases ok with main | aux
  · simp only [divPC,pathPC,decide_eq_true_eq] at div main
    omega
  · exact aux.2

theorem Here.move (ok : Here s) (go : flow s.pc p = true)
    (pc : t.pc = p) (keep : divPC s.pc = true → t.getReg .x1 = s.getReg .x1) : Next t := by
  simp only [flow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at go
  rcases go with (main|⟨a,b⟩)|reject
  · exact Or.inl (Or.inl (pc.symm ▸ main))
  · exact Or.inl (Or.inr ⟨pc.symm ▸ b,by rw [keep a]; exact ok.back a⟩)
  · exact Or.inr (Or.inr (pc.trans reject))

theorem Here.put (ok : Here s) (r : Reg) (v : Word) (a : r ≠ .x1 ∨ divPC s.pc = false)
    (go : flow s.pc p = true) : Next ((s.setReg r v).setPC p) := by
  apply ok.move go rfl
  intro div
  have ne := a.resolve_right (by simp [div])
  cases r <;> first | exact absurd rfl ne | rfl

theorem Here.next {m : Micro} (ok : Here s) (check : allowed s.pc m = true)
    (step : m.exec s = some t) : Next t := by
  cases m <;> simp only [allowed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, bne_iff_ne, Micro.exec] at check step
  case alu r op a b =>
    cases step
    exact ok.put _ _ check.1 check.2
  case load k rd rs off =>
    split at step <;> cases step
    exact ok.put _ _ check.1 check.2
  case store k a b off =>
    split at step <;> cases step
    apply ok.move check rfl
    intro _
    cases k <;> rfl
  case branch op a b off =>
    cases step
    split
    · exact ok.move check.2 rfl (fun _ => rfl)
    · exact ok.move check.1 rfl (fun _ => rfl)
  case jal rd off =>
    cases step
    rcases check with ⟨rfl,go⟩ | ⟨rfl,⟨call,back⟩|⟨a,b⟩⟩
    · exact ok.move go rfl (fun _ => rfl)
    · exact Or.inl (Or.inr ⟨call,back⟩)
    · right
      left
      rw [b,a]
      exact ⟨rfl,rfl,fun d => absurd d (show ¬ Pack.digit 0x621c = true by decide)⟩
  case jalr rd rs off =>
    cases step
    rcases check with ⟨⟨⟨rfl,rfl⟩,rfl⟩,hi⟩
    exact Or.inl (Or.inl (ok.back hi))
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def checkWord (a : ℕ) (w : BitVec 32) : Bool :=
  match decodeInstruction w >>= classify with
  | none => false
  | some m => allowed (BitVec.ofNat 64 a) m

def checkWords : ℕ → List (BitVec 32) → Bool
  | _, [] => true
  | a, w :: ws => checkWord a w && checkWords (a+4) ws

theorem checkWords_at {ws : List (BitVec 32)} {j a : ℕ} {w : BitVec 32}
    (good : checkWords a ws = true) (word : ws[j]? = some w) :
    checkWord (a+4*j) w = true := by
  induction ws generalizing a j with
  | nil => simp at word
  | cons x xs ih =>
    rw [checkWords, Bool.and_eq_true] at good
    cases j with
    | zero =>
      have eq : x = w := Option.some.inj word
      subst w
      exact good.1
    | succ j =>
      rw [show a+4*(j+1) = a+4+4*j by omega]
      exact ih good.2 word

def window (a n : ℕ) := (Signer.image.code.drop ((a-4096)/4)).take n

structure Checked (a n : ℕ) : Prop where
  len : (window a n).length = n
  legacy : CodeAt Signer.image (BitVec.ofNat 64 a) (window a n)
  test : checkWords a (window a n) = true

theorem Checked.step {a n : ℕ} (check : Checked a n) {im : Image}
    (log : CodeAt im (BitVec.ofNat 64 a) (window a n)) {s t : MachineState} {i : Instruction}
    (align : a % 4 = 0) (lower : a ≤ s.pc.toNat) (upper : s.pc.toNat < a+4*n)
    (ok : Here s) (op : fetch Signer.image s = some i) (step : ordinaryStep s i = some t) :
    fetch im s = some i ∧ Next t := by
  have aligned : s.pc.toNat % 4 = 0 := by
    unfold fetch at op
    split at op
    next h => exact h.2
    · contradiction
  let j := (s.pc.toNat-a)/4
  have len : j < (window a n).length := by rw [check.len]; unfold j; omega
  have eq : BitVec.ofNat 64 (a+4*j) = s.pc := by
    have addr : a+4*j = s.pc.toNat := by unfold j; omega
    apply BitVec.eq_of_toNat_eq
    rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt s.pc.isLt]
  have pc : s.pc = BitVec.ofNat 64 a + BitVec.ofNat 64 (4*j) := by
    rw [← eq,BitVec.ofNat_add]
  have word : (window a n)[j]? = some (window a n)[j] := List.getElem?_eq_getElem len
  have dec := (CodeAt.fetch_at check.legacy j _ word s pc).symm.trans op
  refine ⟨(CodeAt.fetch_at log j _ word s pc).trans dec,?_⟩
  have test := checkWords_at check.test word
  rw [checkWord,dec,eq] at test
  cases e : classify i with
  | none => simp [e] at test
  | some m =>
    apply ok.next (m := m)
    · simpa [e] using test
    · rw [classify_sound e] at step
      exact step
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000

theorem helper : Checked 0x151c 18 := by
  have len : (window 0x151c 18).length = 18 := by
    rw [window,List.length_take,List.length_drop,Signer.code_length]
    decide
  refine ⟨len,?_,by decide +kernel⟩
  · exact CodeAt.of_take (by decide) (by decide) (by rw [len]; decide) (by rw [len]; rfl)

theorem four : Checked 0x71a4 40 := by
  have len : (window 0x71a4 40).length = 40 := by
    rw [window,List.length_take,List.length_drop,Signer.code_length]
    decide
  refine ⟨len,?_,by decide +kernel⟩
  · exact CodeAt.of_take (by decide) (by decide) (by rw [len]; decide) (by rw [len]; rfl)

theorem five : Checked 0x725c 40 := by
  have len : (window 0x725c 40).length = 40 := by
    rw [window,List.length_take,List.length_drop,Signer.code_length]
    decide
  refine ⟨len,?_,by decide +kernel⟩
  · exact CodeAt.of_take (by decide) (by decide) (by rw [len]; decide) (by rw [len]; rfl)

theorem six : Checked 0x7314 102 := by
  have len : (window 0x7314 102).length = 102 := by
    rw [window,List.length_take,List.length_drop,Signer.code_length]
    decide
  refine ⟨len,?_,by decide +kernel⟩
  · exact CodeAt.of_take (by decide) (by decide) (by rw [len]; decide) (by rw [len]; rfl)

structure Windows (im : Image) : Prop where
  div : CodeAt im 0x151c (window 0x151c 18)
  h4 : CodeAt im 0x71a4 (window 0x71a4 40)
  h5 : CodeAt im 0x725c (window 0x725c 40)
  h6 : CodeAt im 0x7314 (window 0x7314 102)

theorem lift_one {im : Image} (shared : Windows im) {s t : MachineState} {i : Instruction} (ok : Here s)
    (op : fetch Signer.image s = some i) (step : ordinaryStep s i = some t) :
    fetch im s = some i ∧ Next t := by
  rcases ok with main | aux
  · have orig : Here s := Or.inl main
    simp only [pathPC,decide_eq_true_eq] at main
    rcases main with a|a|a
    · exact four.step shared.h4 (by decide) a.1 a.2 orig op step
    · exact five.step shared.h5 (by decide) a.1 a.2 orig op step
    · exact six.step shared.h6 (by decide) a.1 a.2 orig op step
  · have band : 0x151c ≤ s.pc.toNat ∧ s.pc.toNat < 0x1564 := of_decide_eq_true aux.1
    exact helper.step shared.div (by decide) band.1 band.2 (Or.inr aux) op step
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

variable {s t : MachineState} {n c : ℕ}

theorem not_reject (run : Steps Signer.image s n c t)
    (done : t.pc = 0x74ac) (h : Hash) : s.pc ≠ 0x136c := by
  intro pc
  have e := Signer.Scan.failure pc h (n+2)
  rw [show n+2+3 = 5+n by omega,run.execute,evalWithAnswerFn_map] at e
  by_cases no : t.getReg .x10 = 0
  · rw [Signer.PackTail.zero done no h 0] at e
    have cost := congrArg Execution.cycles e
    change c + 5 = 3 at cost
    omega
  · rw [Signer.PackTail.nonzero done no h 1] at e
    have bad := congrArg Execution.exit e
    change Exit.success = .failure at bad
    contradiction

theorem transport {im : Image} (shared : Windows im) (pack : CodeAt im 0x621c Pack.strip)
    (run : Steps Signer.image s n c t) (h : Hash)
    (start : Next s) (done : t.pc = 0x74ac) :
    Prefix im h ownerStop s t n := by
  induction run with
  | refl => exact Prefix.refl
  | @step s u t i k d op step tail ih =>
    rcases start with here | safe | reject
    · obtain ⟨op',next⟩ := lift_one shared here op step
      have go : ¬ ownerStop s := by
        rcases here with main | ⟨aux,_⟩
        · rintro (a|a) <;> rw [a] at main <;> exact absurd main (by decide)
        · rintro (a|a) <;> rw [a] at aux <;> exact absurd aux (by decide)
      have one : Prefix im h ownerStop s u 1 := Prefix.ordinary go op' step
      rw [Nat.add_comm k 1]
      exact one.trans (ih next done)
    · exact Pack.transport_on pack (.step op step tail) h (Or.inl safe) done
    · exact absurd reject (not_reject (.step op step tail) done h)
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.OwnerPath (Height height)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {s t u v : MachineState} {h : Hash} {i j b : ℕ}

def Typed (s : MachineState) : Prop :=
  ∃ (l : Height) (r n : ℕ) (p : Lower.Pairs) (k : Fin 4) (sig : Wire.Sig2752 k),
    OwnerCodec.Returned l r n p s ∧ n + height l = 36 ∧
    Reveal.Opening.Ready (OwnerCodec.tip r p s) ∧ s.getMem 0x1900 = HT3.word k.val ∧
    OwnerCodec.fields l r p s = Wire.fields sig

structure Layout (im : Image) : Prop where
  dispatch : Branches im
  opening : Windows im
  pack : CodeAt im 0x621c Pack.strip

variable {im : Image}

theorem Typed.path (shared : Layout im) (typed : Typed s) (h : Hash) :
    ∃ t n, Prefix im h ownerStop s t n ∧ n ≤ 84842 ∧
      t.pc = 0x74ac ∧ t.getReg .x10 ≠ 0 := by
  obtain ⟨l,r,k,p,idx,sig,entry,count,ready,prof,eq⟩ := typed
  have beginRun := dispatch shared.dispatch l s h entry.pc entry.ok
  obtain ⟨u,n,c,body,limit,out⟩ := selected entry
  obtain ⟨w,more,call,values,_,arg⟩ := OwnerCodec.assembled out count ready
  have valid : Signer.PackValid.Valid w.mem idx :=
    Signer.PackValue.fields_valid (values.trans eq)
  obtain ⟨z,d,cycles,run,le,cap,keep,high,temp,_⟩ :=
    Signer.PackValid.body (k := idx) call.pc (arg.trans prof) valid
  obtain ⟨y,copy,last,regs,_,_⟩ := Signer.PackTail.transfer high temp
  have ret : (Signer.PackTail.returned y 1).pc = 0x74ac := by
    change y.getReg .x1 &&& ~~~1#64 = _
    rw [regs .x1 (by decide),keep,call.ra]
    rfl
  have here : Next (dispatched l s) := by
    refine Or.inl (Or.inl ?_)
    change pathPC (OwnerPath.entry l) = true
    cases l <;> decide
  have old := (((body.trans more).trans run).trans copy).trans (Signer.PackTail.accept last)
  have path := transport shared.opening shared.pack old h here ret
  have heightBound : height l ≤ 6 := by cases l <;> decide
  refine ⟨_,_,beginRun.trans path,by omega,ret,?_⟩
  exact (show (1 : Word) ≠ 0 by decide)
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
