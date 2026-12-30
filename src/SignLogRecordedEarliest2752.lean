import SignLogRecordedWriter2752

/-! See SignLogRecordedEarliest2752.md and SignLogRecordedCanonical2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.CapIssue.Recorded
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogCap (VisitProgram answer)
open Alias29.U2752.SignerLog.Reader (Plan)
open Uniform2752.Digest (Place Mark pick)
open Uniform2752.PhysSelect (addrEq excluded)
open Uniform2752.GiveUp.Phys (selectPhys selectPhys_some)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)

variable {z : MachineState} {h : Hash} {i j : Nat} {fs : History Place}
    {tag : Mark} {V : VisitProgram} {L : Records} {p : Place}

theorem Trace.separated (trace : Trace z h tag V i j fs) :
    fs.Pairwise fun later prior => ¬ addrEq prior.2 later.1 prior.1 := by
  induction trace with
  | start => exact .nil
  | skip _ _ ih => exact ih
  | retry _ sel _ ih =>
    exact List.pairwise_cons.mpr ⟨fun a mem same =>
      (selectPhys_some sel).2 ⟨a,mem,same⟩,ih⟩

private theorem older {e b : Nat × Place × Stage}
    (ord : L.Pairwise fun x y => y.1 < x.1)
    (sep : (L.map Prod.snd).Pairwise fun x y => ¬ addrEq y.2 x.1 y.1)
    (he : e ∈ L) (hb : b ∈ L) (lt : b.1 < e.1) :
    ¬ addrEq b.2.2 e.2.1 b.2.1 := by
  induction L with
  | nil => cases he
  | cons a L ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp ord
    rw [List.map_cons] at sep
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp he with rfl | hin
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact (Nat.lt_irrefl _ lt).elim
      · exact head _ (List.mem_map.mpr ⟨b,hb,rfl⟩)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact (Nat.lt_asymm lt (before _ hin)).elim
      · exact ih tail rest hin hb

theorem Ledger.cover (d : Ledger z h tag V i j fs L) {u : Nat} (lt : u < i)
    (hit : pick tag (answer z h u) = some p) :
    ∃ b ∈ L, b.1 ≤ u ∧ addrEq b.2.2 p b.2.1 := by
  have off : ∀ q : Place, (fun _ : Place => false) q = true → ¬ excluded fs q :=
    fun _ bad => by cases bad
  rcases (d.planPast off).missed u lt p hit with ⟨l,paid⟩ | ⟨v,hv,q,l,atV,paid,same⟩
  · change ∃ q, (u,q,Plan.stage l) ∈ L at paid
    obtain ⟨q,mem⟩ := paid
    have eq : q = p := Option.some.inj ((d.source _ mem).1.symm.trans hit)
    subst q
    refine ⟨_,mem,Nat.le_refl _,?_⟩
    change addrEq (Plan.stage l) p p
    cases Plan.stage l <;> rfl
  · change ∃ w, (v,w,Plan.stage l) ∈ L at paid
    obtain ⟨w,mem⟩ := paid
    have eq : w = q := Option.some.inj ((d.source _ mem).1.symm.trans atV)
    subst w
    refine ⟨_,mem,Nat.le_of_lt hv,?_⟩
    change Plan.address (Plan.stage l) q = Plan.address (Plan.stage l) p at same
    change p ∈ Plan.address (Plan.stage l) q
    rw [same]
    change addrEq (Plan.stage l) p p
    cases Plan.stage l <;> rfl

theorem Ledger.first (d : Ledger z h tag V i j fs L)
    (trace : Trace z h tag V i j fs) {e : Nat × Place × Stage}
    (entry : e ∈ L) {u : Nat} (hit : pick tag (answer z h u) = some e.2.1) :
    e.1 ≤ u := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨b,mem,le,same⟩ := d.cover (Nat.lt_trans lt (d.before e entry)) hit
  exact older d.ordered (d.entries.symm ▸ trace.separated) entry mem
    (Nat.lt_of_le_of_lt le lt) same

theorem Ledger.firstSelected (d : Ledger z h tag V i j fs L)
    (sel : selectPhys tag fs (answer z h i) = some p) {u : Nat}
    (hit : pick tag (answer z h u) = some p) : i ≤ u := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨b,mem,_,same⟩ := d.cover lt hit
  apply (selectPhys_some sel).2
  rw [← d.entries]
  exact ⟨b.2,List.mem_map.mpr ⟨b,mem,rfl⟩,same⟩

def Canonical (z : MachineState) (h : Hash) (tag : Mark)
    (fs : History Place) (L : Records) : Prop :=
  L.map Prod.snd = fs ∧
  ∀ e ∈ L, pick tag (answer z h e.1) = some e.2.1 ∧
    ∀ u < e.1, pick tag (answer z h u) ≠ some e.2.1

variable {M : Records}

theorem Canonical.unique (left : Canonical z h tag fs L)
    (right : Canonical z h tag fs M) : L = M := by
  have eq := left.1.trans right.1.symm
  have a := left.2
  have b := right.2
  clear left right
  induction L generalizing M with
  | nil =>
    cases M with
    | nil => rfl
    | cons => cases eq
  | cons x xs ih =>
    cases M with
    | nil => cases eq
    | cons y ys =>
      rw [List.map_cons,List.map_cons] at eq
      obtain ⟨proj,tail⟩ := List.cons.inj eq
      obtain ⟨hx,mx⟩ := a x (List.mem_cons_self ..)
      obtain ⟨hy,my⟩ := b y (List.mem_cons_self ..)
      have same : x.2.1 = y.2.1 := congrArg Prod.fst proj
      have le : x.1 ≤ y.1 := Nat.le_of_not_gt fun lt => mx y.1 lt (by rw [same]; exact hy)
      have ge : y.1 ≤ x.1 := Nat.le_of_not_gt fun lt => my x.1 lt (by rw [← same]; exact hx)
      have head : x = y := Prod.ext (Nat.le_antisymm le ge) proj
      have rest : xs = ys := by
        apply ih
        all_goals first
          | exact tail
          | exact fun e mem => a e (List.mem_cons_of_mem x mem)
          | exact fun e mem => b e (List.mem_cons_of_mem y mem)
      rw [head,rest]

theorem Ledger.canonical (d : Ledger z h tag V i j fs L)
    (trace : Trace z h tag V i j fs) : Canonical z h tag fs L :=
  ⟨d.entries,fun e mem => ⟨(d.source e mem).1,fun _ lt hit =>
    Nat.not_lt_of_ge (d.first trace mem hit) lt⟩⟩

theorem Ledger.unique (d : Ledger z h tag V i j fs L)
    (trace : Trace z h tag V i j fs) (other : Ledger z h tag V i j fs M) : L = M :=
  (d.canonical trace).unique (other.canonical trace)

theorem Trace.ledger_iff (tr : Trace z h tag V i j fs) :
    Ledger z h tag V i j fs L ↔ Canonical z h tag fs L := by
  refine ⟨fun d => d.canonical tr,fun c => ?_⟩
  obtain ⟨M,d⟩ := tr.ledger
  rw [c.unique (d.canonical tr)]
  exact d

theorem Trace.ledger_transfer {W : VisitProgram} {k : Nat}
    (tr : Trace z h tag V i j fs) (tr' : Trace z h tag W k j fs) :
    Ledger z h tag V i j fs L ↔ Ledger z h tag W k j fs L :=
  tr.ledger_iff.trans tr'.ledger_iff.symm

#print axioms Trace.separated
#print axioms older
#print axioms Ledger.cover
#print axioms Ledger.first
#print axioms Ledger.firstSelected
#print axioms Canonical.unique
#print axioms Ledger.canonical
#print axioms Ledger.unique
#print axioms Trace.ledger_iff
#print axioms Trace.ledger_transfer
end Alias29.U2752.SignerLog.CapIssue.Recorded
end
