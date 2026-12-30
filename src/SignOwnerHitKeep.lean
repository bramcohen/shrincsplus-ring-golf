import SignOwnerHitCost

/-! Neither callback path changes the owner frames or the list region.
The credit word is debited exactly once on a paid call. Both paths
keep the owner inputs, including the decoded salt. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word loc Kept)
open Lazy (source peer frame_nat)
open Attached.Route (WalkFrame OwnerInputs)
open OwnerOffer
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t u v w : MachineState} {i j k n m r : Nat}
  {d : Nat → Nat} {q : Hash} {a : BitVec 256}

def HeapKept (s t : MachineState) :=
  ∀ x : Word, 0x101000 ≤ x.toNat → t.getMem x = s.getMem x

theorem Dispatch.heap (r : Dispatch h q s t) : HeapKept s t := by
  cases r with
  | empty _ _ _ _ _ mem => exact fun x _ => congrFun mem x
  | paid _ _ done =>
    intro x hx
    refine done.frame _ ⟨.inr (by omega),.inr (by omega),.inr (by omega),?_⟩ ?_
    all_goals rintro rfl; exact absurd hx (by decide)

theorem Dispatch.inputs (r : Dispatch h q s t) : OwnerInputs s t := by
  cases r with
  | empty _ _ _ _ _ mem => exact fun x _ => congrFun mem x
  | paid _ _ done =>
    intro x hx
    refine done.frame _ ⟨by unfold OwnerOffer.Outside; omega,by omega,by omega,?_⟩ ?_
    all_goals rintro rfl; exact absurd hx (by decide)

theorem Dispatch.debit (r : Dispatch h q s t) :
    (count t).toNat + VisitData.offerFee s = (count s).toNat := by
  unfold VisitData.offerFee
  cases r with
  | empty none _ _ _ _ mem =>
    have eq : count t = count s := by
      change extractWord32 (t.getMem 0x100010) 0 = extractWord32 (s.getMem 0x100010) 0
      rw [show t.getMem 0x100010 = s.getMem 0x100010 from congrFun mem _]
    rw [if_pos none,eq,Nat.add_zero]
  | paid more _ done =>
    have eq : count t = count s - 1 := done.debit
    have pos : 1 ≤ (count s).toNat :=
      Nat.pos_of_ne_zero (fun e => more (BitVec.eq_of_toNat_eq e))
    rw [if_neg more,eq,BitVec.toNat_sub_of_le (show (1 : BitVec 32) ≤ count s from pos),
      show (1 : BitVec 32).toNat = 1 from rfl]
    omega

theorem HeapKept.atFrame (f : HeapKept s t) (lt : j < 128) (off : Word)
    (small : off.toNat ≤ 24) : t.getMem (framePtr j+off) = s.getMem (framePtr j+off) := by
  have := frame_nat lt
  apply f
  rw [BitVec.toNat_add_of_lt (by omega)]
  omega

theorem HeapKept.first (f : HeapKept s t) (lt : j < 128) :
    TopSeek.first t (framePtr j) = TopSeek.first s (framePtr j) := by
  rw [TopSeek.first,TopSeek.first,f _ (by rw [frame_nat lt]; omega)]

theorem HeapKept.update (f : HeapKept s t) : Update s t 1 0 := by
  refine ⟨by decide,f.first (by decide),?_,fun x lo _ _ _ => f x lo⟩
  rw [endAt,endAt,word,word,f.atFrame (by decide) _ (by decide),Nat.mul_zero,Nat.add_zero]

theorem HeapKept.inventory (f : HeapKept s t) (v : Inventory h s d) : Inventory h t d := by
  have hi : 1 < 2*h.count := by have := width h; omega
  have y := v.move f.update (by simpa using (v.cells 1 le_rfl hi).size)
  have eq : bump d 1 0 = d := by funext i; simp [bump]
  rw [eq] at y
  exact y

theorem HeapKept.funds (f : HeapKept s t) (h : Height) : remaining h t = remaining h s := by
  have eq (i : Nat) (lt : i < 128) : slots t i = slots s i := by
    unfold slots endAt limitAt
    rw [word,word,f.atFrame lt _ (by decide),f.atFrame lt _ (by decide)]
    rfl
  have hi : 2*h.count-1 < 128 := by have := width h; omega
  unfold remaining
  generalize 2*h.count-1 = k at hi ⊢
  induction k with
  | zero => rfl
  | succ k ih => rw [Seek.funds,Seek.funds,eq _ hi,ih (by omega)]

theorem HeapKept.phase (f : HeapKept s t) (lt : j < 64) (v : Phase s d j) : Phase t d j :=
  v.move lt (f.atFrame (by omega) _ (by decide)) (fun _ hi => f.first hi) (fun _ _ => rfl)

theorem HeapKept.pending (f : HeapKept s t) (v : Pending s d 1 n k) : Pending t d 1 n k := by
  have step := f.atFrame (j := 1) (by decide) 24 (by decide)
  refine ⟨v.drawn,?_,?_,v.seen⟩
  · rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,step]
    exact v.step
  · rw [word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,step,
      Lazy.partner,Lazy.record,f.first (by unfold peer; omega)]
    exact v.cursor

#print axioms Dispatch.inputs
#print axioms Dispatch.debit
#print axioms HeapKept.inventory
#print axioms HeapKept.funds
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
