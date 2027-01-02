import SignPackValidBounds

/-! Positive execution of the complete signer pack call. The valid-input
proof maintains the source and accumulator invariant at every actual
digit call, so it can take the checked success path at every branch. -/
namespace Alias29.U2752.Signer.PackValid
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PackValue
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

variable {s : MachineState} {m : Memory} {v : Value} {k : Fin 4} {i : Nat}

section Path
open PackPrefix
variable {rs : List Nat} {pc : Word} {len : Nat}

def Done (m : Memory) (v : Value) (s : MachineState) (rs : List Nat) (len : Nat) : Prop :=
  ∃ t d c, Steps image s d c t ∧ d ≤ c ∧ c ≤ len + 432*rs.length ∧
    t.getReg .x1 = s.getReg .x1 ∧ t.pc = 0x67fc ∧ Ready t 0 ∧
    Holds m t.mem (paths m rs v)

private theorem loaded {x : Word} (step : Steps program s 1 1 (load s pc x))
    (run : Done m v (load s pc x) rs len) : Done m v s rs (len+1) := by
  obtain ⟨t,d,c,tail,dc,bound,save,out⟩ := run
  exact ⟨_,_,_,step.trans tail,by omega,by omega,save,out⟩

private theorem pathCall {r : Nat} {ws : List (BitVec 32)}
    (ready : Ready s (rs.length+1)) (state : Holds m s.mem v)
    (allow : Allowed m (r::rs)) (cap : (paths m (r::rs) v).limit ≤ 2^(8*203))
    (step : Steps program s 1 1 (call s pc)) (bound : rs.length < 36)
    (radix : 0 < r ∧ r ≤ 8585216) (reg : s.getReg .x7 = BitVec.ofNat 64 r)
    (here : CodeAt program (pc+4) ws)
    (tail : ∀ u v', u.pc = pc+4 → Ready u rs.length → u.getReg .x7 = BitVec.ofNat 64 r →
      Holds m u.mem v' → (paths m rs v').limit ≤ 2^(8*203) → Done m v' u rs ws.length) :
    Done m v s (r::rs) (ws.length+1) := by
  have even : ((call s pc).getReg .x31).toNat % 2 = 0 := by
    change (pc+4).toNat % 2 = 0
    have := here.2.1
    omega
  let z := call s pc
  have a := ready.forCall pc
  have src : z.getReg .x3 = addr (144+rs.length) := by
    change s.getReg .x3 = _
    rw [ready.field, addr, show 0x70d68+24*(rs.length+1) = 0x70000+24*(144+rs.length) by omega]
  have width : (z.getReg .x6).toNat = 104 := by rw [show z.getReg .x6 = 104 from a.width]; rfl
  have rad : (z.getReg .x7).toNat = r := by
    rw [show z.getReg .x7 = _ from reg, bv_ofNat_toNat_of_lt (by omega)]
  obtain ⟨_,_,_,_,_,pos,lo,hi⟩ := a.arguments bound
  rw [width] at pos
  rw [Allowed] at allow
  rw [paths] at cap
  have fits := (paths_limit rs allow.2
    (push m (144+rs.length) 104 (17288+104*rs.length) r v)).trans cap
  obtain ⟨u,d,c,run,le,b,ret,updated⟩ :=
    digit (s := z) rfl state (by omega) src width (by decide) (by decide)
      pos lo (by omega) a.temp a.limit even rad allow.1 fits
  have next := a.advance ret.fields ret.cursor (ret.regs _ (by decide))
    (ret.regs _ (by decide)) (ret.regs _ (by decide))
  obtain ⟨t,d',c',rest,le',b',save,out⟩ :=
    tail u _ ret.pc next ((ret.regs _ (by decide)).trans reg) updated cap
  exact ⟨_,_,_,(step.trans run).trans rest,by omega,by rw [List.length_cons]; omega,
    save.trans (ret.regs .x1 (by decide)),out⟩

/-- Interpret the checked profile script while retaining the arithmetic
precondition on the unprocessed tail of the radix list. -/
private theorem executePath {ws : List (BitVec 32)} {reg : Option Word}
    (checked : check ws pc reg rs = true) (here : CodeAt program pc ws) (p : s.pc = pc)
    (h : Ready s rs.length) (known : Known s reg) (bound : rs.length ≤ 36)
    (state : Holds m s.mem v) (allow : Allowed m rs) (cap : (paths m rs v).limit ≤ 2^(8*203)) :
    Done m v s rs ws.length := by
  induction ws generalizing pc reg rs s v with
  | nil => simp [check] at checked
  | cons w ws ih =>
    have fetch := here.fetch s p
    rw [check] at checked
    split at checked
    · rename_i imm decode
      have step : Steps program s 1 1 (load s pc (luiVal imm)) := by
        refine .step (fetch.trans decode) ?_ (.refl _)
        simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, load, p, luiVal]
      refine loaded step (ih checked here.tail rfl (h.load _ _) ?_ bound state allow cap)
      intro a ha
      obtain rfl := Option.some.inj ha
      rfl
    · rename_i imm decode
      let x := s.getReg .x7 + signExtend12 imm
      have step : Steps program s 1 1 (load s pc x) := by
        refine .step (fetch.trans decode) ?_ (.refl _)
        simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, load, p, x]
      refine loaded step (ih checked here.tail rfl (h.load _ _) ?_ bound state allow cap)
      intro a ha
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp ha
      rw [← known y hy]
      rfl
    · rename_i off decode
      cases rs with
      | nil => contradiction
      | cons r rs =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
        obtain ⟨⟨⟨target,val⟩,range⟩,tail⟩ := checked
        have step : Steps program s 1 1 (call s pc) := by
          refine .step (fetch.trans decode) ?_ (.refl _)
          simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, call, p, target]
        subst reg
        refine pathCall h state allow cap step (by simpa using bound) range
          (known _ rfl) here.tail ?_
        intro u v' cp rd rv hold fit
        rw [Allowed] at allow
        refine ih tail here.tail cp rd ?_ (by simp at bound; omega) hold allow.2 fit
        intro x e
        obtain rfl := Option.some.inj e
        exact rv
    · rename_i off decode
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at checked
      obtain ⟨⟨target,rfl⟩,rfl⟩ := checked
      have step : Steps program s 1 1 (s.setPC 0x67fc) := by
        refine .step (fetch.trans decode) ?_ (.refl _)
        simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, p, target, MachineState.setReg]
      exact ⟨_,1,1,step,le_rfl,by simp,rfl,rfl,⟨h.field,h.offset,h.temp,h.width,h.limit⟩,state⟩
    · contradiction

theorem prefixRun (pc : s.pc = 0x621c) (prof : s.getReg .x10 = BitVec.ofNat 64 k.val)
    (ok : Valid s.mem k) :
    ∃ t d c, Steps image s d c t ∧ d ≤ c ∧ c ≤ 16771 ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.pc = 0x67fc ∧ Ready t 0 ∧
      Holds s.mem t.mem (paths s.mem (radices k) zero) := by
  obtain ⟨u,setup,here,ready,save,_,_,mem⟩ := dispatch pc k prof
  have init : Holds s.mem u.mem zero := by
    rw [show u.mem = clearedMem s from mem]
    exact start s
  have cap : (paths s.mem (radices k) zero).limit ≤ 2^(8*203) :=
    (common_limit (i := 0) (j := 144) (m := s.mem) (v := paths s.mem (radices k) zero)
      (by decide) le_rfl).trans (capacity s.mem k)
  obtain ⟨t,d,c,path,le,b,keep,out⟩ := executePath (verified k) (found k) here
    (by rw [length_radices]; exact ready) (fun _ e => by contradiction)
    (by rw [length_radices]) init ok.path cap
  rw [length_radices, show (script k).length = count k from
    length_words _ _ (bounds k).2.2.1] at b
  have lim := cost_le k
  unfold costBound at lim
  exact ⟨_,_,_,setup.trans path,by omega,by omega,keep.trans save,out⟩

end Path

section Common
open PackCommon
variable {ra sp : Word}

private theorem commonCall (valid : Valid m k)
    (cap : (common m v 144).limit ≤ 2^(8*203))
    (hi : i < 144) (cur : Ready (invariant m v) ra sp (i+1) s) :
    ∃ t d c, Steps image s d c t ∧ d ≤ c ∧
      c ≤ (site i).count + (if mark i then 2 else 0) + 432 ∧
      Ready (invariant m v) ra sp i t := by
  obtain ⟨t,start,setup⟩ := call i hi cur.here
  obtain ⟨a,hold,marks⟩ := arguments cur hi setup
  obtain ⟨width,ne,_,radix,lo,up,_,_,even,_⟩ := PackCommon.valid i hi
  rw [bits] at up
  have w : (t.getReg .x6).toNat = (site i).width := by
    rw [a.width, PackCommon.word, bv_ofNat_toNat_of_lt (by omega)]
  have p : (t.getReg .x4).toNat = bits i + (site i).width := by
    rw [a.low, PackCommon.word, bv_ofNat_toNat_of_lt (by omega)]
  have rad : (t.getReg .x7).toNat = (site i).radix := by
    rw [a.radix, PackCommon.word, bv_ofNat_toNat_of_lt (by omega)]
  have src : t.getReg .x3 = addr i := by
    rw [a.field, ptr, PackCommon.word, addr, show 0x6ffe8+24*(i+1) = 0x70000+24*i by omega]
  have eq : common m v (144-i) =
      push m i (site i).width (bits i) (site i).radix (common m v (144-(i+1))) := by
    rw [show 144-i = 144-(i+1)+1 by omega, common, show 143-(144-(i+1)) = i by omega]
  have fits := (common_limit (m := m) (v := v) (i := 144-i) (by omega) le_rfl).trans cap
  rw [eq] at fits
  unfold invariant at hold
  obtain ⟨u,d,c,run,le,bound,ok,mem⟩ := digit a.pc hold (by omega) src w width ne p lo
    (by omega) a.temp a.limit (by rw [a.link, even]) rad (valid.commonDigit hi) fits
  have ret : Return t u := by
    refine ⟨ok.pc,ok.fields,ok.cursor,?_⟩
    intro r hr
    apply ok.regs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rw [← eq] at mem
  obtain ⟨z,step,next⟩ := advance hi cur setup a marks ret (ok.regs .x1 (by decide)) mem
  exact ⟨_,_,_,(start.trans run).trans step,by omega,by omega,next⟩

private theorem commonRun (valid : Valid m k)
    (cap : (common m v 144).limit ≤ 2^(8*203))
    (hi : i ≤ 144) (cur : Ready (invariant m v) ra sp i s) :
    ∃ t d c, Steps image s d c t ∧ d ≤ c ∧ c ≤ cost i ∧
      Ready (invariant m v) ra sp 0 t := by
  induction i generalizing s with
  | zero => exact ⟨s,0,0,.refl _,le_rfl,le_rfl,cur⟩
  | succ i ih =>
    obtain ⟨u,d,c,run,le,bound,next⟩ := commonCall valid cap (by omega) cur
    obtain ⟨t,d',c',path,le',bound',result⟩ := ih (by omega) next
    rw [cost]
    exact ⟨_,_,_,run.trans path,by omega,by omega,result⟩

/-- All 180 digits complete, leaving the byte-copy arguments ready. -/
theorem body (pc : s.pc = 0x621c) (prof : s.getReg .x10 = BitVec.ofNat 64 k.val)
    (valid : Valid s.mem k) :
    ∃ t d c, Steps image s d c t ∧ d ≤ c ∧ c ≤ 79415 ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.pc = 0x68b4 ∧ t.getReg .x5 = 0x72000 ∧
      Holds s.mem t.mem (encode s.mem k) := by
  obtain ⟨u,d,c,path,le,bound,keep,here,ready,hold⟩ := prefixRun pc prof valid
  let init := paths s.mem (PackPrefix.radices k) zero
  have start : Ready (invariant s.mem init) (u.getReg .x1) (u.getReg .x2) 144 u := by
    refine ⟨⟨rfl,rfl,ready.field,?_,ready.temp,ready.limit,hold⟩,here,fun _ h => False.elim (by omega)⟩
    rw [show bits 144 = 17288 by decide +kernel]
    exact ready.offset
  obtain ⟨t,d',c',tail,le',bound',out⟩ :=
    commonRun (v := init) valid (capacity s.mem k) le_rfl start
  rw [show cost 144 = 62644 by decide +kernel] at bound'
  exact ⟨_,_,_,path.trans tail,by omega,by omega,out.link.trans keep,out.here,out.temp,out.mem⟩

end Common

/-- Starting at the actual packer call, the 180 field bounds suffice for
a successful HALT and the exact 2,752-byte result for every hash function. -/
theorem run (pc : s.pc = 0x74a4) (base : s.getReg .x2 = 0x18d0)
    (prof : s.getMem 0x1900 = BitVec.ofNat 64 k.val) (valid : Valid s.mem k) :
    ∃ t c, c ≤ 80441 ∧ Encoded s t ∧
      ∀ (h : Hash) (fuel : Nat), evalWithAnswerFn h (Riscv.execute image (fuel+80441) s) =
        ⟨.success, t, c, 0⟩ := by
  obtain ⟨u,entry,here,ra,profile,mem,_⟩ := PackTail.enter pc base
  obtain ⟨z,d,c,path,le,bound,save,done,temp,hold⟩ :=
    body here (profile.trans prof) (by rw [mem]; exact valid)
  obtain ⟨t,bytes,_,halt⟩ := PackTail.packed done temp (save.trans ra)
  rw [mem] at hold
  refine ⟨t,2+c+1024,by omega,result k prof hold bytes,?_⟩
  intro h fuel
  rw [show fuel+80441 = (fuel+(80441-(2+d)-1024)+1024)+(2+d) by omega,
    (entry.trans path).execute, evalWithAnswerFn_map, halt]
  rfl

end Alias29.U2752.Signer.PackValid
