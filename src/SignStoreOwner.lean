import SignStoreOwnerTree
import SignHistoryRetry

/-! Owner selection after the menu clear and the branches after search.
The three trees have different sizes and distinct call and return sites. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def select4 : Code := [0x02013423, 0x81013583, 0x84813403, 0x00400393, 0x00740c63]
def select5 : Code := [0x00500393, 0x0c740463]
def select6 : Code := [0x00600393, 0x16740c63]
def invalid : Code := [0x9e4fa06f]

abbrev four.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x2) (.c 0xfffffffffffff848#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r7 := (.c 4#64), r8 := e1, r11 := (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffff810#64))) }, [(⟨(some (.reg .x2)), 40#64⟩, (.c 0#64))], [.valid ⟨(some (.reg .x2)), 0xfffffffffffff848#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffff810#64⟩ 8, .valid ⟨(some (.reg .x2)), 40#64⟩ 8]⟩, (.ite .eq e1 (.c 4#64) (.c 0x718c#64) (.c 0x7178#64)), .branch, 5, 5⟩
theorem four : (symRun {} select4 0x7164#64 5) = some four.res := by rfl
abbrev five.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.c 5#64) }, [], []⟩, (.ite .eq (.reg .x8) (.c 5#64) (.c 0x7244#64) (.c 0x7180#64)), .branch, 2, 2⟩
theorem five : (symRun {} select5 0x7178#64 2) = some five.res := by rfl
abbrev six.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.c 6#64) }, [], []⟩, (.ite .eq (.reg .x8) (.c 6#64) (.c 0x72fc#64) (.c 0x7188#64)), .branch, 2, 2⟩
theorem six : (symRun {} select6 0x7180#64 2) = some six.res := by rfl
abbrev bad.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.c 0x136c#64), .jump, 1, 1⟩
theorem bad : (symRun {} invalid 0x7188#64 1) = some bad.res := by rfl

private theorem select_at : CodeAt image 0x7164 (select4 ++ select5 ++ select6 ++ invalid) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def Height.call : Height → Word
  | .four => 0x718c | .five => 0x7244 | .six => 0x72fc

def Height.jal : Height → BitVec 32
  | .four => 0x334000ef | .five => 0x1e5000ef | .six => 0x110010ef

def Height.jumpReject : Height → BitVec 32
  | .four => 0x9d4fa06f | .five => 0x91cfa06f | .six => 0x864fa06f

def Height.jumpRetry : Height → BitVec 32
  | .four => 0xab0fa06f | .five => 0x9f8fa06f | .six => 0x940fa06f

def Height.wrapper (h : Height) : Code :=
  [h.jal, 0x00400313, 0x00651463, h.jumpReject, 0x00051463, h.jumpRetry]

theorem wrapper_at (h : Height) : CodeAt image h.call h.wrapper := by
  cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

def Height.selectCost : Height → Nat
  | .four => 5 | .five => 7 | .six => 9

variable {s t : MachineState} {h : Height}

private theorem call_tree (pc : s.pc = h.call) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = h.entry ∧ t.getReg .x1 = h.link ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x11 = s.getReg .x11 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have op := CodeAt.fetch_at (wrapper_at h) 0 h.jal rfl s (pc.trans (BitVec.add_zero _).symm)
  cases h
  · have q := Steps.of_jal_ra (off := 0x334) (op.trans rfl)
    rw [pc] at q
    exact ⟨_,q,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  · have q := Steps.of_jal_ra (off := 0x9e4) (op.trans rfl)
    rw [pc] at q
    exact ⟨_,q,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  · have q := Steps.of_jal_ra (off := 0x1110) (op.trans rfl)
    rw [pc] at q
    exact ⟨_,q,rfl,rfl,rfl,rfl,fun _ => rfl⟩

private theorem first (pc : s.pc = 0x7164) (base : s.getReg .x2 = 0x18d0) :
    ∃ t, Steps image s 5 5 t ∧
      t.pc = (if s.getMem 4376 = 4 then 0x718c else 0x7178) ∧
      t.getReg .x8 = s.getMem 4376 ∧ t.getReg .x11 = s.getMem 4320 ∧
      t.getReg .x2 = 0x18d0 ∧ t.getMem 0x18f8 = 0 ∧
      ∀ a, a ≠ 0x18f8 → t.getMem a = s.getMem a := by
  have code : CodeAt image 0x7164 select4 := CodeAt.sub select_at 0 5 (by decide)
  refine ⟨_,symRun_sound four code s pc ?_,?_,?_,?_,base,?_,?_⟩
  · simp only [Result.obligs, four.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]
    decide
  · simp only [Result.toState_pc, four.res, E.eval, BinOp.eval, CmpOp.eval, base, beq_iff_eq]
    rfl
  · simp only [Result.toState_getReg, four.res, RegFile.get, E.eval, BinOp.eval, base]
    rfl
  · simp only [Result.toState_getReg, four.res, RegFile.get, E.eval, BinOp.eval, base]
    rfl
  · simp only [Result.toState_getMem, four.res, memEval, Addr.eval, E.eval, base]
    rfl
  · intro a ne
    apply Result.toState_getMem_frame
    simp only [four.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro x rfl
    simp only [Addr.eval, E.eval, base]
    exact ne

private theorem second (pc : s.pc = 0x7178) :
    Steps image s 2 2 (five.res.toState s) ∧
      (five.res.toState s).pc = (if s.getReg .x8 = 5 then 0x7244 else 0x7180) := by
  have code : CodeAt image 0x7178 select5 := CodeAt.sub select_at 5 2 (by decide)
  refine ⟨symRun_sound five code s pc True.intro,?_⟩
  simp only [Result.toState_pc, five.res, E.eval, CmpOp.eval, beq_iff_eq]
  rfl

private theorem third (pc : s.pc = 0x7180) :
    Steps image s 2 2 (six.res.toState s) ∧
      (six.res.toState s).pc = (if s.getReg .x8 = 6 then 0x72fc else 0x7188) := by
  have code : CodeAt image 0x7180 select6 := CodeAt.sub select_at 7 2 (by decide)
  refine ⟨symRun_sound six code s pc True.intro,?_⟩
  simp only [Result.toState_pc, six.res, E.eval, CmpOp.eval, beq_iff_eq]
  rfl

private theorem select_tree (pc : s.pc = 0x7164) (base : s.getReg .x2 = 0x18d0)
    (height : s.getMem 4376 = h.value) :
    ∃ t, Steps image s h.selectCost h.selectCost t ∧ t.pc = h.call ∧
      t.getReg .x11 = s.getMem 4320 ∧ t.getReg .x2 = 0x18d0 ∧ t.getMem 0x18f8 = 0 ∧
      ∀ a, a ≠ 0x18f8 → t.getMem a = s.getMem a := by
  obtain ⟨u,r,p,x,y,b,z,m⟩ := first pc base
  rw [height] at p x
  cases h
  · exact ⟨u,r,p.trans rfl,y,b,z,m⟩
  · obtain ⟨q,e⟩ := second (s := u) (p.trans rfl)
    rw [x] at e
    exact ⟨_,r.trans q,e.trans rfl,y,b,z,m⟩
  · obtain ⟨q,e⟩ := second (s := u) (p.trans rfl)
    rw [x] at e
    obtain ⟨v,g⟩ := third (s := five.res.toState u) (e.trans rfl)
    have eq : (five.res.toState u).getReg .x8 = 6 := x
    rw [eq] at g
    exact ⟨_,(r.trans q).trans v,g.trans rfl,y,b,z,m⟩

/-- The dispatch rejects every unsupported height. -/
theorem invalid_height (pc : s.pc = 0x7164) (base : s.getReg .x2 = 0x18d0)
    (other : ∀ h : Height, s.getMem 4376 ≠ h.value) :
    ∃ t, Steps image s 10 10 t ∧ t.pc = 0x136c ∧ t.getReg .x2 = 0x18d0 ∧
      ∀ a, a ≠ 0x18f8 → t.getMem a = s.getMem a := by
  obtain ⟨u,r,p,x,_,b,_,m⟩ := first pc base
  obtain ⟨q,e⟩ := second (s := u) (p.trans (if_neg (other .four)))
  obtain ⟨v,g⟩ := third (s := five.res.toState u)
    (e.trans (if_neg (by rw [x]; exact other .five)))
  have last : (six.res.toState (five.res.toState u)).pc = 0x7188 := by
    have val : (five.res.toState u).getReg .x8 = s.getMem 4376 := x
    rw [g,val,if_neg (show s.getMem 4376 ≠ 6 from other .six)]
  have code : CodeAt image 0x7188 invalid := CodeAt.sub select_at 9 1 (by decide)
  exact ⟨_,((r.trans q).trans v).trans (symRun_sound bad code _ last True.intro),rfl,b,m⟩

def Height.total (h : Height) := h.selectCost + 1 + h.cost

theorem total_steps :
    Height.four.total = 808 ∧ Height.five.total = 1584 ∧ Height.six.total = 3129 :=
  ⟨rfl,rfl,rfl⟩

def Survives (s t : MachineState) : Prop :=
  ∀ a, a ≠ 0x18f8 → OutsideTree a → t.getMem a = s.getMem a

theorem Survives.retry (keep : Survives s t) (a : Word) (ha : RetryWord a) :
    t.getMem a = s.getMem a := by
  apply keep
  · rintro rfl; exact absurd ha (by unfold RetryWord; decide)
  rcases ha with small|high
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold OutsideTree <;> decide
  · refine ⟨?_,.inr (by omega),.inr (by omega)⟩
    rintro rfl; exact absurd high (by decide)

theorem Survives.keeps (keep : Survives s t) : Keeps s t := by
  intro a ha
  apply keep.retry
  rcases ha with rfl|rfl|hi
  · exact .inl (by decide)
  · exact .inl (by decide)
  · exact .inr hi

theorem Survives.history (keep : Survives s t) (a : Word) (ha : Bitmap.Region a) :
    t.getMem a = s.getMem a := by
  unfold Bitmap.Region at ha
  apply keep
  · rintro rfl; exact absurd ha (by decide)
  refine ⟨?_,.inl (by omega),.inl (by omega)⟩
  rintro rfl; exact absurd ha (by decide)

theorem Survives.menu (keep : Survives s t) (i : Nat) (hi : i < 8192) :
    t.getMem (Menu.flag i) = s.getMem (Menu.flag i) := by
  have bound : (Menu.flag i).toNat = 0x80000 + 64*i + 56 := by
    rw [Menu.flag, Menu.ptr, atByte, BitVec.toNat_add, BitVec.toNat_ofNat,
      show (56 : Word).toNat = 56 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  apply keep
  · intro e; rw [e] at bound; change 0x18f8 = _ at bound; omega
  refine ⟨?_,.inl (by omega),.inl (by omega)⟩
  intro e; rw [e] at bound; change 0x2008 = _ at bound; omega

/-- The state base and the height word suffice all the way to the first seek. -/
theorem to_seek_installed (pc : s.pc = 0x7164) (base : s.getReg .x2 = 0x18d0)
    (height : s.getMem 4376 = h.value) :
    ∃ t, Steps image s h.total h.total t ∧ Seeking h t ∧ Installed h t ∧ t.getReg .x2 = 0x18d0 ∧
      t.getMem 0x100000 = h.link ∧ t.getMem 0x100008 = s.getMem 4320 ∧
      t.getMem 0x2008 = s.getMem 4320 ∧ t.getMem 0x18f8 = 0 ∧ Survives s t := by
  obtain ⟨u,r,p,pos,b,pad,m⟩ := select_tree pc base height
  obtain ⟨v,q,e,link,x,y,g⟩ := call_tree p
  obtain ⟨t,k,d,trace,f,a,c,j,keep⟩ := setup_tree_installed e
  exact ⟨t,(r.trans q).trans k,d,trace,f.trans (x.trans b),a.trans link,c.trans (y.trans pos),
    j.trans (y.trans pos),(keep _ (by unfold OutsideTree; decide)).trans ((g _).trans pad),
    fun a ne ha => (keep a ha).trans ((g a).trans (m a ne))⟩

theorem to_seek (pc : s.pc = 0x7164) (base : s.getReg .x2 = 0x18d0)
    (height : s.getMem 4376 = h.value) :
    ∃ t, Steps image s h.total h.total t ∧ Seeking h t ∧ t.getReg .x2 = 0x18d0 ∧
      t.getMem 0x100000 = h.link ∧ t.getMem 0x100008 = s.getMem 4320 ∧
      t.getMem 0x2008 = s.getMem 4320 ∧ t.getMem 0x18f8 = 0 ∧ Survives s t := by
  obtain ⟨t,run,seek,_,more⟩ := to_seek_installed pc base height
  exact ⟨t,run,seek,more⟩

#print axioms to_seek
#print axioms invalid_height
end Alias29.U2752.Signer.Scan.Stores.Owner
