import Alias29TreeBoth
namespace Alias29.Images.Tree.Retain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp FieldTree
open SparseAt (addr)
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 175000
variable {m : Mode} {sk : SecretKey} {s t u : MachineState} {i : Nat} {xs : List Value}

abbrev Book := List Sparse.Slots

def Same (n : Nat) (s t : MachineState) :=
  ∀ a : Word, 0xde0000 ≤ a.toNat → a.toNat < addr n 0 0 → t.getMem a = s.getMem a

def Stored (n : Nat) (s : MachineState) (cs : Book) : Prop :=
  cs.length = n ∧ ∀ i < n, slotsAt s i (cs.getD i [])

theorem Same.trans {n : Nat} (h : Same n s t) (r : Same n t u) : Same n s u :=
  fun a l j => (r a l j).trans (h a l j)

theorem transfer {n : Nat} {c : Sparse.Slots} (h : Same n s t) (hi : i < n) (hn : n ≤ 412)
    (p : slotsAt s i c) : slotsAt t i c := by
  intro x hx j hj
  change x < 22 at hx
  obtain ⟨l,m,b,r⟩ := p x hx j hj
  have keep (a : Nat) (ha : addr i x j ≤ a) (hb : a ≤ addr i x j + 16) :
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
    by_cases e : a < 2^64
    · apply h <;> rw [bv_ofNat_toNat_of_lt e] <;> unfold addr at * <;> omega
    · unfold addr at hb
      omega
  exact ⟨l,(keep _ le_rfl (by omega)).trans m,(keep _ (by omega) (by omega)).trans b,
    (keep _ (by omega) le_rfl).trans r⟩

theorem Stored.keep {n : Nat} {cs : Book} (p : Stored n s cs) (h : Same n s t) (hn : n ≤ 412) : Stored n t cs :=
  ⟨p.1,fun i hi => transfer h hi hn (p.2 i hi)⟩
theorem Stored.append {cs : Book} {c : Sparse.Slots} (p : Stored i s cs) (v : slotsAt s i c) :
    Stored (i+1) s (cs++[c]) := by
  have len := p.1
  refine ⟨by simp [len],?_⟩
  intro j hj
  rw [getD_snoc cs c [] j (by omega)]
  split_ifs
  · first | exact p.2 _ (by omega) | exact (show j=i by omega).symm ▸ v
  · first | exact p.2 _ (by omega) | exact (show j=i by omega).symm ▸ v

#print axioms Stored.append
end
end Alias29.Images.Tree.Retain
