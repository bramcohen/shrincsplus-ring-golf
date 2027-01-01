import SignOwnerHeapBounds
import JoinLabelWords

/-! The modulus register survives each inner-row store and loop test.
Every inner frame therefore holds a fitted modulus, including frames
beyond the leftmost one in a row. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word Span loc Kept)
open Uniform2752.JoinLabel (divisor)
open Lazy (frame_nat frame_span)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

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

theorem modulus_of_rows {rs : List Row} {cs ms : List Nat} {v w : MachineState}
    (trace : RowsTrace rs 1 v w) (sizes : Schedule rs cs 1)
    (fields : SetupFields rs ms) (check : Checks rs ms 1 h.count)
    (heap : v.getReg .x13 = 0x101000) (id : v.getReg .x14 = 0)
    (mem : t.mem = w.mem) (lo : 1 ≤ j) (hi : j < h.count) : Modulus t j := by
  obtain ⟨m,fit,f⟩ := installed trace sizes fields check
    (by decide) heap (fun _ => id) lo hi
  have prior : Prior (j+1) _ t := fun x _ => congrFun mem x
  have value := (prior.innerFields (by omega) f).modulus
  refine ⟨m,fit,(congrArg (BitVec.zeroExtend 64) value).trans ?_⟩
  have := fit.2.1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_setWidth,atByte,divisor,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (show m < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]

theorem modulus (e : Installed h t) (lo : 1 ≤ j) (hi : j < h.count) : Modulus t j := by
  obtain ⟨_,_,trace,_,heap,id,_,_,mem⟩ := e
  exact modulus_of_rows trace (schedule h) (setupFields h) (checks h) heap id mem lo hi

#print axioms installed_at
#print axioms installed
#print axioms modulus
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap
