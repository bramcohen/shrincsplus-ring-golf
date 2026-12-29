import SignLogCapOwnerFrame2752

/-! See docs/reduction/SignLogCapOwnerRest2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree Entry Snapshot Outside)
open Signer.Scan.Stores.OwnerOffer.Callback (Done Away)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Append (Chain pointer)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {s u t : MachineState} {l : Tree} {p : Place} {c : Fin (newCT 0)}
    {ps : List Word} {q d : Word} {x y : RowLabel} {xs : List RowLabel} {b : Bool}
    {reply : BitVec 256}

private theorem high_mem (done : Done l u t reply) (w : Word) (hi : 0x100070 ≤ w.toNat) :
    t.getMem w = u.getMem w := by
  apply done.frame
  · unfold Away Outside
    refine ⟨by omega,by omega,by omega,?_⟩
    rintro rfl
    exact absurd hi (by decide)
  · rintro rfl
    exact absurd hi (by decide)

def FixedFrom (n : ℕ) (u t : MachineState) :=
  ∀ w : Word, n ≤ w.toNat → t.getMem w = u.getMem w

def Room (n : ℕ) (w : Word) := n+8 ≤ w.toNat ∧ w.toNat+32 ≤ 2^32

variable {n : ℕ} {z : Site}

private theorem high_ptr (done : FixedFrom n u t) (w : Word) (hi : n+8 ≤ w.toNat) :
    pointer t w = pointer u w := by
  unfold pointer
  rw [WordMem.getWord32_eq,WordMem.getWord32_eq,done _ (by rw [alignToDword_toNat]; omega)]

private theorem link_bound (entry : Room n q) :
    n+8 ≤ (q+28).toNat ∧ (q+28).toNat < 2^32 := by
  unfold Room at entry
  have off : (28 : Word).toNat = 28 := rfl
  rw [BitVec.toNat_add_of_lt (by omega)]
  constructor <;> omega

private theorem links (done : FixedFrom n u t) (chain : Chain u q ps d)
    (start : n+8 ≤ q.toNat) (entries : ∀ w ∈ ps, Room n w) : Chain t q ps d := by
  induction chain with
  | nil valid zero => exact .nil valid ((high_ptr done _ start).trans zero)
  | cons valid read node tail ih =>
    exact .cons valid ((high_ptr done _ start).trans read) node
      (ih (link_bound (entries _ (List.mem_cons_self ..))).1
        (fun w hw => entries w (List.mem_cons_of_mem _ hw)))

private theorem high_record (done : FixedFrom n u t) (record : Record u q x)
    (e : Room n q) : Record t q x := by
  unfold Room at e
  unfold Record
  have off : (8 : Word).toNat = 8 := rfl
  rw [done q (by omega),done (q+8)
    (by rw [BitVec.toNat_add_of_lt (by omega)]; omega)]
  exact record

private theorem records (done : FixedFrom n u t) (data : List.Forall₂ (Record u) ps xs)
    (entries : ∀ w ∈ ps, Room n w) : List.Forall₂ (Record t) ps xs := by
  induction data with
  | nil => exact .nil
  | cons head _ ih =>
    exact .cons (high_record done head (entries _ (List.mem_cons_self ..)))
      (ih fun v hv => entries v (List.mem_cons_of_mem _ hv))

theorem fixed_contents (data : Contents u q ps d xs) (done : FixedFrom n u t)
    (start : n+8 ≤ q.toNat) (entries : ∀ w ∈ ps, Room n w) : Contents t q ps d xs :=
  ⟨links done data.chain start entries,records done data.labels entries⟩

theorem Routed.after_call (go : Routed z s u b y x ps d xs)
    (entries : ∀ w ∈ ps, Room n w) (done : FixedFrom n u t)
    (node : t.getReg .x4 = u.getReg .x4)
    (cursor : t.getMem (alignToDword (Scan.cur s)) = u.getMem (alignToDword (Scan.cur s))) :
    ∃ q qs, ps = q::qs ∧ Scan.saved t = q+28 ∧ Scan.selected t = q+28 ∧
      Contents t (Scan.selected t) qs d xs := by
  obtain ⟨w,qs,eq,mem,_,sel,tail⟩ := go.rest
  rw [eq] at entries
  have rest (v : Word) (hv : v ∈ qs) := entries v (List.mem_cons_of_mem w hv)
  have bounds := link_bound (entries w (List.mem_cons_self ..))
  have nz : w+28 ≠ 0 := by
    intro e
    rw [e] at bounds
    have low := bounds.1
    change n+8 ≤ 0 at low
    omega
  have fits : ((w+28).truncate 32).zeroExtend 64 = w+28 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
      BitVec.toNat_setWidth,Nat.mod_eq_of_lt bounds.2]
  have pos : Scan.cur t = Scan.cur s :=
    congrArg (· + 28) (node.trans (go.regs .x4 (by decide)))
  have unchanged : pointer t (Scan.cur s) = pointer u (Scan.cur s) := by
    unfold pointer
    rw [WordMem.getWord32_eq,WordMem.getWord32_eq,cursor]
  have saved : Scan.saved t = w+28 := by
    unfold Scan.saved
    rw [pos,unchanged]
    unfold pointer
    have get : u.getWord32 (Scan.cur s) =
        (s.setWord32 (Scan.cur s) ((w+28).truncate 32)).getWord32 (Scan.cur s) := by
      simp only [WordMem.getWord32_eq,MachineState.getMem,mem]
    rw [get,WordMem.getWord32_setWord32_same]
    exact fits
  have next : Scan.selected t = w+28 := by rw [Scan.selected,saved,if_neg nz]
  rw [sel] at tail
  refine ⟨w,qs,eq,saved,next,?_⟩
  rw [next]
  exact ⟨links done tail.chain bounds.1 rest,records done tail.labels rest⟩

theorem Routed.after_owner (go : Routed (.owner l) s u b y x ps d xs)
    (f : OwnerFrame l p c s ps) (done : Done l u t reply) :
    ∃ q qs, ps = q::qs ∧ Scan.saved t = q+28 ∧ Scan.selected t = q+28 ∧
      Contents t (Scan.selected t) qs d xs := by
  refine go.after_call (n := 0x100070) ?_ (high_mem done)
    (congrArg Snapshot.node done.snapshot) ?_
  · intro w hw
    have e := f.others w hw
    unfold Entry at e
    unfold Room
    constructor <;> omega
  · apply high_mem done
    unfold Scan.cur
    rw [f.node]
    decide

end Alias29.U2752.LogHeads.Bucket.Site
