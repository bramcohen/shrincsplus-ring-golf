import SignOwnerHeapBounds
import JoinLabelWords
import SignOwnerLazyWalk

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word Span loc Kept)
open Uniform2752.JoinLabel (divisor)
open Lazy (frame_nat frame_span)
set_option autoImplicit false

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

section
variable {h : Height} {s t u : MachineState} {i j k n m r cap : Nat} {c : Nat → Nat}

def Modulus (s : MachineState) (i : Nat) :=
  ∃ m, Uniform2752.JoinLabel.Fits m ∧ word s (framePtr i) 12 = divisor m

def steady (n : Nat) : Prop :=
  match symRun {} (test false n) 0x1000 (test false n).length with
  | none => False
  | some r => r.st.regs.r15 = .reg .x15

private theorem preserve (a : Effect (body false) s t) (b : Effect (test false n) t u)
    (valid : steady n) : u.getReg .x15 = s.getReg .x15 := by
  obtain ⟨r,run,eq⟩ := a
  have same : r = inner.res := Option.some.inj (run.symm.trans inner)
  rw [same] at eq
  obtain ⟨r,run,out⟩ := b
  rw [steady,run] at valid
  rw [out]
  simp only [SymState.toState_getReg,RegFile.get,valid,E.eval]
  rw [eq]
  rfl

def Checks : List Row → List Nat → Nat → Nat → Prop
  | [],[],i,lim => lim ≤ i
  | a::as,m::ms,i,lim =>
      (i < lim → a.leaf = false ∧ Uniform2752.JoinLabel.Fits m ∧ steady (2*i)) ∧ Checks as ms (2*i) lim
  | _,_,_,_ => False

private theorem checks (h : Height) : Checks h.rows (moduli h) 1 h.count := by
  cases h <;> repeat' refine And.intro (fun lt => ?_) ?_
  all_goals first
    | exact ⟨rfl,by unfold Uniform2752.JoinLabel.Fits; decide,rfl⟩
    | exact False.elim (by revert lt; decide)
    | rw [Checks]; decide

private theorem atNode (row : RowTrace false n i k s t)
    (valid : Layout (test false n) (.reg .x16) (.reg .x17)) (guard : steady n)
    (heap : s.getReg .x13 = 0x101000) (records : s.getReg .x16 = atByte (32*cap))
    (tags : s.getReg .x17 = atByte (4*cap)) (div : s.getReg .x15 = atByte m)
    (lt : j < k) : Inner (i+j) m 0 t := by
  induction row generalizing j with
  | nil => omega
  | @cons i k s a b t c bound store check rest ih =>
    have changed := (store.move c bound).1
    obtain ⟨_,_,_,base,_,reg,tg⟩ := check.layout valid
    cases j with
    | zero =>
      exact (RowTrace.cons c bound store check rest).innerFields valid
        heap records tags div (by simp) (by omega)
    | succ j =>
      have next := ih (j := j) (base.trans (changed.base.trans heap))
        (reg.trans (changed.records.trans records)) (tg.trans (changed.tags.trans tags))
        ((preserve store check guard).trans div) (by omega)
      rw [show i+(j+1) = i+1+j by omega]
      exact next

def rowModulus : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | m::ms, i, j => if j < 2*i then m else rowModulus ms (2*i) j

theorem installed_at {rs : List Row} {ms cs : List Nat} (trace : RowsTrace rs i s t)
    (valid : Schedule rs cs i) (values : SetupFields rs ms) (check : Checks rs ms i k)
    (pos : 0 < i) (heap : s.getReg .x13 = 0x101000)
    (id : cs ≠ [] → s.getReg .x14 = 0) (lo : i ≤ j) (hi : j < k) :
    Uniform2752.JoinLabel.Fits (rowModulus ms i j) ∧ Inner j (rowModulus ms i j) 0 t := by
  induction trace generalizing ms cs with
  | nil =>
    cases ms with
    | nil => rw [Checks] at check; omega
    | cons => exact False.elim values
  | @cons i s v w t r rs prep walk rest ih =>
    cases ms with
    | nil => exact False.elim values
    | cons m ms =>
      cases cs with
      | nil => exact False.elim valid
      | cons c cs =>
        rw [Schedule] at valid
        rw [SetupFields] at values
        rw [Checks] at check
        obtain ⟨setup,guard,last,valid⟩ := valid
        obtain ⟨active,fit,steady⟩ := check.1 (by omega)
        obtain ⟨_,_,_,base,owner,b,d⟩ := prep.layout setup
        have changed := (walk.installed guard (base.trans heap) b d).1
        have next : cs ≠ [] → w.getReg .x14 = 0 :=
          fun _ => (changed.number active).trans (owner.trans (id (by simp)))
        have frame := changed.base.trans (base.trans heap)
        by_cases here : j < 2*i
        · rw [rowModulus,if_pos here]
          have prior := (rest.installed valid (by omega) frame next).1
          rw [active] at walk guard
          obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le lo
          exact ⟨fit,prior.innerFields here (atNode walk guard steady (base.trans heap) b d
            (prep.fieldsSet values.1).1 (by omega))⟩
        · rw [rowModulus,if_neg here]
          exact ih valid values.2 check.2 (by omega) frame next (by omega)

theorem installed {rs : List Row} {ms cs : List Nat} (trace : RowsTrace rs i s t)
    (valid : Schedule rs cs i) (values : SetupFields rs ms) (check : Checks rs ms i k)
    (pos : 0 < i) (heap : s.getReg .x13 = 0x101000)
    (id : cs ≠ [] → s.getReg .x14 = 0) (lo : i ≤ j) (hi : j < k) :
    ∃ m, Uniform2752.JoinLabel.Fits m ∧ Inner j m 0 t := by
  have a := installed_at trace valid values check pos heap id lo hi
  exact ⟨_,a⟩

theorem modulus (e : Installed h t) (lo : 1 ≤ j) (hi : j < h.count) : Modulus t j := by
  obtain ⟨_,_,trace,_,heap,id,_,_,mem⟩ := e
  obtain ⟨m,fit,f⟩ := installed trace (schedule h) (setupFields h) (checks h)
    (by decide) heap (fun _ => id) lo hi
  have prior : Prior (j+1) _ t := fun x _ => congrFun mem x
  have value := (prior.innerFields (by omega) f).modulus
  refine ⟨m,fit,(congrArg (BitVec.zeroExtend 64) value).trans ?_⟩
  have := fit.2.1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_setWidth,atByte,divisor,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (show m < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
end

variable {h : Height} {s t u : MachineState} {i j k n m r cap : Nat} {c : Nat → Nat}

structure Inventory (h : Height) (s : MachineState) (c : Nat → Nat) : Prop where
  cells : ∀ j, 1 ≤ j → j < 2*h.count → Bounds h s j (c j)
  moduli : ∀ j, 1 ≤ j → j < h.count → Modulus s j

theorem Inventory.installed (e : Installed h s) : Inventory h s (fun _ => 0) :=
  ⟨fun _ lo hi => initial e lo hi,fun _ lo hi => modulus e lo hi⟩

def bump (c : Nat → Nat) (j d : Nat) (i : Nat) := if i = j then c i + d else c i

/-- The touched frame can change its list header and STEP/CUR.
The two cases used here are d = 0 for a scan and d = 1 for an append. -/
structure Update (s t : MachineState) (j d : Nat) : Prop where
  bound : j < 128
  start : TopSeek.first t (framePtr j) = TopSeek.first s (framePtr j)
  finish : endAt t j = endAt s j + 32*d
  keep : ∀ x : Word, 0x101000 ≤ x.toNat → x.toNat < 0x103000 →
    x ≠ framePtr j → x ≠ framePtr j+24 → t.getMem x = s.getMem x

variable {d : Nat}

private theorem Update.head (a : Update s t j d) (hi : i < 128) (ne : i ≠ j) :
    t.getMem (framePtr i) = s.getMem (framePtr i) := by
  have x := frame_nat hi
  have y := frame_nat a.bound
  apply a.keep _ (by omega) (by omega)
  · intro eq
    rw [eq] at x
    omega
  · intro eq
    have off : (24:Word).toNat = 24 := rfl
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at x
    omega

private theorem Update.static (a : Update s t j d) (hi : i < 128)
    (x : Word) (off : x.toNat = 8 ∨ x.toNat = 16 ∨ x.toNat = 40) :
    t.getMem (framePtr i+x) = s.getMem (framePtr i+x) := by
  have p := frame_nat hi
  have q := frame_nat a.bound
  have pos : (framePtr i+x).toNat = (framePtr i).toNat + x.toNat :=
    BitVec.toNat_add_of_lt (by omega)
  apply a.keep _ (by omega) (by omega)
  · intro eq
    rw [eq] at pos
    omega
  · intro eq
    have off : (24:Word).toNat = 24 := rfl
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at pos
    omega

theorem Update.field (a : Update s t j d) (hi : i < 128)
    (x : Nat) (off : x = 8 ∨ x = 12 ∨ x = 16 ∨ x = 20 ∨ x = 40) :
    word t (framePtr i) x = word s (framePtr i) x := by
  rw [word,word,a.static hi _ (by rcases off with rfl|rfl|rfl|rfl|rfl <;> decide)]

theorem Update.first (a : Update s t j d) (hi : i < 128) :
    TopSeek.first t (framePtr i) = TopSeek.first s (framePtr i) := by
  by_cases eq : i = j
  · subst i; exact a.start
  · rw [TopSeek.first,TopSeek.first,a.head hi eq]

theorem Update.length (a : Update s t j d) (hi : i < 128) :
    Heap.endAt t i = Heap.endAt s i + 32*(if i = j then d else 0) := by
  split
  · next eq => subst i; exact a.finish
  · next ne =>
    rw [Heap.endAt,Heap.endAt,word,word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,
      BitVec.add_zero,a.head hi ne,Nat.mul_zero,Nat.add_zero]

theorem Update.bounds (a : Update s t j d) (b : Bounds h s i (c i)) (hi : i < 128)
    (ok : endAt s j + 32*d ≤ limitAt s j) : Bounds h t i (bump c j d i) := by
  have start : beginAt t i = beginAt s i := congrArg BitVec.toNat (a.first hi)
  have limit : limitAt t i = limitAt s i := congrArg BitVec.toNat (a.field hi 8 (by decide))
  have count := b.count
  have endEq := a.length hi
  refine ⟨by rw [start]; exact b.low,by rw [start]; exact b.align,?_,?_,
    by rw [limit]; exact b.high,(a.field hi 20 (by decide)).trans b.parent,?_,?_⟩
  · unfold bump
    rw [start,endEq]
    by_cases eq : i = j
    · rw [if_pos eq,if_pos eq]; omega
    · rw [if_neg eq,if_neg eq]; omega
  · obtain ⟨cap,room,bound,leaf⟩ := b.capacity
    refine ⟨cap,?_,by rw [start,limit,bound],leaf⟩
    unfold bump
    split
    · next eq => subst i; omega
    · exact room
  · intro inner
    exact (a.field hi 16 (by decide)).trans (b.inner inner)
  · intro leaf
    rw [a.field hi 16 (by decide),a.field hi 40 (by decide)]
    exact b.leaf leaf

theorem Inventory.move (v : Inventory h s c) (a : Update s t j d)
    (ok : endAt s j + 32*d ≤ limitAt s j) : Inventory h t (bump c j d) := by
  have bound := (width h).2
  refine ⟨fun i lo hi => a.bounds (v.cells i lo hi) (by omega) ok,?_⟩
  intro i lo hi
  obtain ⟨m,fit,eq⟩ := v.moduli i lo hi
  exact ⟨m,fit,(a.field (i := i) (by omega) 12 (by decide)).trans eq⟩

theorem Inventory.append (v : Inventory h s c) (a : Update s t j 1)
    (lo : 1 ≤ j) (hi : j < 2*h.count) (room : endAt s j < limitAt s j) :
    Inventory h t (bump c j 1) := v.move a ((v.cells j lo hi).room room)

theorem Inventory.same (v : Inventory h s c) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (keep : ∀ x, x ≠ framePtr j+24 → t.getMem x = s.getMem x) :
    Inventory h t c := by
  have head := keep (framePtr j) (by simp)
  have bound := (width h).2
  have a : Update s t j 0 := by
    refine ⟨by omega,?_,?_,fun x _ _ _ ne => keep x ne⟩
    · rw [TopSeek.first,TopSeek.first,head]
    · rw [endAt,endAt,word,word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,
        BitVec.add_zero,head,Nat.mul_zero,Nat.add_zero]
  have eq : bump c j 0 = c := by funext i; simp [bump]
  rw [← eq]
  exact v.move a (by simpa using (v.cells j lo hi).size)

theorem Inventory.kept (v : Inventory h s c) (mem : t.mem = s.mem) :
    Inventory h t c :=
  v.same (j := 1) le_rfl (by have := width h; omega) (fun x _ => congrFun mem x)

theorem Inventory.scan (v : Inventory h s c) (b : Lazy.Row s j n k)
    (hi : j < h.count) (out : Lazy.Result h s t j n k r) :
    Inventory h t c := v.same b.low (by omega) out.change.mem

end Alias29.U2752.Signer.Scan.Stores.Owner.Heap
