import SignHalfTable2752
import SignUpperSplitData

/-! The selected signer builds two ordinary count tables. HT1 and HT3
share the width-43 table, HT2 reuses HT0's width-54 table. Only HT3
reads an extra left row after the first digit is restricted to width 42. -/
namespace Alias29.U2752.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open Alias29.Images.Dp (DpInMem cntW cnt_lt64)
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
open OfferUpper (Level)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1300000

namespace UpperDecode

variable {s t u : MachineState}

private theorem ordinary43 (rows : DpInMem t 0x10000 43 397) :
    Ordinary 0x10000 43 t := by
  intro n hn j hj
  change j ≤ 397 at hj
  rw [ptr,show 0x10000 + 512 + n*8192 + j*8 = 0x10000 + 8192*n + 512 + 8*j by omega,
    rows n hn j hj,bv_ofNat_toNat_of_lt (cnt_lt64 (by decide) hn _),HalfDecode.uniform_count]

private theorem first42 (j : Nat) :
    (∑ d ∈ Finset.range 42, if d ≤ j then cntW 43 10 (j-d) else 0) = lcount .three j := by
  have tail : Fin.tail (left .three) = (fun _ : Fin 10 => 43) := by
    funext i
    exact left_width .three i.succ (by simp)
  rw [lcount,Rank.ways_eq, Rank.by_digit (n:=10),show left .three 0 = 42 by decide]
  apply Finset.sum_congr rfl
  intro d _
  rw [Rank.digitBlock,tail,HalfDecode.uniform_count]

theorem from_rows (counts : Counts.Done s t) (row : Narrow.Done t u) : Table .three u := by
  have both := row.tables counts.ht3 counts.ht0
  refine ⟨ordinary43 both.1,?_⟩
  intro _ j hj
  have addr : ptr (leftBase .three) 11 j = Narrow.addr 160256 j := by
    change BitVec.ofNat 64 (0x11000 + 512 + 11*8192 + j*8) =
      BitVec.ofNat 64 (160256 + 8*j)
    congr 1
    omega
  rw [addr,row.count counts.ht3 counts.pad j hj,first42]

/-- The width-43 table and the 398 words of the additional HT3 row. -/
def Cell (a : Word) : Prop :=
  (∃ n ≤ 11, ∃ j ≤ 397, a = ptr 0x10000 n j) ∨
  (∃ j ≤ 397, a = ptr 0x11000 11 j)

theorem Cell.bounds {a : Word} (d : Cell a) : 0x10000 ≤ a.toNat ∧ a.toNat < 0x28000 := by
  rcases d with ⟨n,hn,j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · rw [ptr_nat (by decide) hn (by omega)]; omega
  · rw [ptr_nat (by decide) (by decide) (by omega)]; omega

theorem Cell.outside {a : Word} (d : Cell a) : Scan.Outside a :=
  Scan.Retained.outside (.inl (by have := d.bounds; omega))

theorem Table.preserve (tab : Table .three s)
    (frame : ∀ a, Cell a → t.getMem a = s.getMem a) : Table .three t := by
  constructor
  · intro n hn j hj
    rw [base,frame _ (.inl ⟨n,hn,j,hj,rfl⟩)]
    exact tab.ordinary n hn j hj
  · intro _ j hj
    rw [leftBase,frame _ (.inr ⟨j,hj,rfl⟩)]
    exact tab.narrow rfl j hj

theorem table_of_both (a : HalfDecode.Table s) (b : Table .three s)
    (l : Level) : Table l s := by
  cases l with
  | one => exact ⟨b.ordinary,fun h => by cases h⟩
  | two => exact ⟨a,fun h => by cases h⟩
  | three => exact b

end UpperDecode

namespace Scan

/-- The additional memory needed beyond the HT0 scan invariant. -/
def lowerRows : Projection := fun m =>
  ∃ s, UpperDecode.Table .three s ∧
    ∀ a (ha : UpperDecode.Cell a), m ⟨a,ha.outside⟩ = s.getMem a

theorem stable_lower : Stable lowerRows UpperDecode.Cell := by
  constructor
  · intro a ha
    have := ha.bounds
    exact .inl (by omega)
  · rintro m m' ⟨s,tab,eq⟩ keep
    exact ⟨s,tab,fun a ha => (keep _ ha).trans (eq _ ha)⟩

def allCounts : Projection := fun m => countMemory m ∧ lowerRows m

def CountCell (a : Word) := HalfDecode.Cell a ∨ UpperDecode.Cell a

theorem CountCell.bounds {a : Word} (d : CountCell a) :
    0x10000 ≤ a.toNat ∧ a.toNat < 0x40000 := by
  rcases d with h | h <;> have := h.bounds <;> omega

theorem stable_allCounts : Stable allCounts CountCell := stable_counts.and stable_lower

def withAllCounts (entry : MachineState) (h : Hash) : Invariant :=
  withMemory entry h allCounts

theorem records_allCounts (entry : MachineState) (h : Hash) :
    Records (withAllCounts entry h) := records_withMemory _ _ _

variable {entry s t : MachineState} {h : Hash} {mark : Mark}
  {n k : Nat} {st : St} {p : Place}

theorem allCounts.tables (ok : allCounts (Bitmap.mem s)) (l : Level) :
    UpperDecode.Table l s := by
  obtain ⟨v,tab,eq⟩ := ok.2
  exact UpperDecode.table_of_both ok.1 (tab.preserve (fun a ha => eq _ ha)) l

theorem allCounts.preserve (ok : allCounts (Bitmap.mem s))
    (mem : ∀ a, CountCell a → t.getMem a = s.getMem a) : allCounts (Bitmap.mem t) :=
  stable_allCounts.keep _ _ ok (fun _ ha => mem _ ha)

theorem Live.lower (live : Live entry h mark (withAllCounts entry h) n k st s) :
    Live entry h mark (withCounts entry h) n k st s :=
  Live.project (P:=allCounts) (Q:=countMemory) live (fun _ m => m.1)

theorem Live.upper (live : Live entry h mark (withAllCounts entry h) n k st s)
    (l : Level) : UpperDecode.Table l s := allCounts.tables live.tables.2 l

theorem Live.upper_frame (live : Live entry h mark (withAllCounts entry h) n k st s)
    (mem : ∀ a, CountCell a → t.getMem a = s.getMem a) (l : Level) :
    UpperDecode.Table l t := by
  exact allCounts.tables (allCounts.preserve live.tables.2 mem) l

theorem Paying.counts {i : Nat} {a : BitVec 256} (pay : Paying s t i a p)
    (live : Live entry h mark (withAllCounts entry h) n k st s) :
    t.getReg .x2 = 0x18d0 ∧ allCounts (Bitmap.mem t) :=
  ⟨(pay.keep _ (by decide)).trans live.target.state,
    allCounts.preserve live.tables.2 (fun b hb => pay.outside b (stable_allCounts.bounds _ hb).outside)⟩

theorem Paying.upper {i : Nat} {a : BitVec 256} (pay : Paying s t i a p)
    (live : Live entry h mark (withAllCounts entry h) n k st s)
    (l : Level) : UpperDecode.Table l t :=
  allCounts.tables (pay.counts live).2 l

end Scan
end Alias29.U2752.Signer
