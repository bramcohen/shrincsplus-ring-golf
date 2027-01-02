import SignLogBootBanks2752
import HT3WorkspaceFrame
import HT3FirstReturn2752

/-! Frames at the actual heap writes. The record bound includes both
label slots and is stricter than Group.slotOK at the first HT0 buffer. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open LeafMark (Mode Runs)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {h : Hash} {m : Mode} {s t u : MachineState} {q : Word}
  {i j k n : Nat} {d l r up b : Word} {a : BitVec 256}

theorem bank_node (lo : 0x800000 ≤ q.toNat) (hj : j ≤ 824) : q ≠ addr j := by
  rintro rfl
  rw [Frames.addr_nat hj] at lo
  omega

theorem bank_cursor (lo : 0x800000 ≤ q.toNat) (hj : j ≤ 824) : q ≠ addr j + 24 := by
  rintro rfl
  have e := Frames.addr_nat hj
  have off : (24 : Word).toNat = 24 := rfl
  rw [BitVec.toNat_add_of_lt (by omega)] at lo
  omega

theorem bank_first (above : FirstEntry.AboveRecord s t) (parent : FirstEntry.Parent t u) :
    BankFrame s u := by
  intro q lo _
  exact (parent.keep q (bank_node lo (by decide : 512 ≤ 824))
    (bank_cursor lo (by decide : 256 ≤ 824))).trans (above q (by omega))

theorem bank_twins (out : TopTwins.Exit s t n b) (table : TopTwins.Layout s n)
    (node : s.getReg .x4 = addr j) (hj : j ≤ 824)
    (limit : (s.getReg .x8).toNat + 32 ≤ 0x800000) : BankFrame s t := by
  intro q low _
  obtain ⟨u,scan,_,rest⟩ := out.scan
  rw [rest _ (by rw [node]; exact bank_node low hj)]
  rcases scan with ⟨_,_,same⟩ | ⟨i,hi,_,_,_,update⟩
  · exact same q
  have lo := table.before
  rw [node,Frames.addr_nat hj] at lo
  have entries := table.entries
  have index := table.slot_bound hi
  have off : (24 : Word).toNat = 24 := rfl
  have sep (p : Word) (high : p.toNat ≤ (s.getReg .x8).toNat) : q ≠ p + 24 := by
    rintro rfl
    rw [BitVec.toNat_add_of_lt (by omega)] at low
    omega
  rw [update,if_neg (sep _ le_rfl),if_neg (sep _ (by omega))]

theorem bank_inserted (out : Matched.Inserted b s t a n k)
    (node : s.getReg .x4 = addr j) (hj : j ≤ 824)
    (limit : (TopHash.slot s).toNat + 32 ≤ 0x800000) : BankFrame s t := by
  obtain ⟨u,fresh,done⟩ := out.scan
  obtain ⟨v,parsed,pos,store⟩ := fresh.saved
  refine BankFrame.trans ?_ (bank_twins done fresh.layout (fresh.frame.trans node) hj
    (by rw [fresh.record]; exact limit))
  intro q low _
  refine (store.mem _ ?_).trans (parsed.mem _ (.inr (by omega)))
  rw [pos]
  omega

theorem bank_step (p : TopSeek.AfterZero (addr j) s t) (hj : j ≤ 824) :
    BankFrame s t := fun q lo _ => p.keep q (bank_cursor lo hj)

theorem bank_descend (p : TopSeek.Kept s t) : BankFrame s t :=
  fun q _ _ => congrFun p.mem q

theorem EmptyUpdate.banks (e : EmptyUpdate s t d l r a n)
    (node : s.getReg .x4 = addr j) (hj : j ≤ 824) (slot : d.toNat + 32 ≤ 0x800000) :
    BankFrame s t := by
  intro q lo _
  exact e.keep q (by rw [node]; exact bank_node lo hj) (.inr (by omega)) (.inr (by omega))

theorem LazyJoin.banks (x : LazyJoin m h s t u (addr j) up d l r n)
    (hj : j ≤ 824) (slot : d.toNat + 32 ≤ 0x800000) : BankFrame s u := by
  intro q lo _
  exact x.keep q (bank_node lo hj) (bank_cursor lo hj) (.inr (by omega)) (.inr (by omega))

theorem bank_pool (hi : i < 824)
    (slot : d.toNat + 32 ≤ Group.Lazy.base i + 32 * Frames.capacity i) :
    d.toNat + 32 ≤ 0x800000 := by
  have bound := (poolBelowBoot hi).2
  omega

theorem LazyJoin.poolBanks (x : LazyJoin m h s t u (addr j) up d l r n)
    (hj : j ≤ 824) (hi : i < 824)
    (slot : d.toNat + 32 ≤ Group.Lazy.base i + 32 * Frames.capacity i) :
    BankFrame s u := x.banks hj (bank_pool hi slot)

#print axioms bank_node
#print axioms bank_cursor
#print axioms bank_first
#print axioms bank_twins
#print axioms bank_inserted
#print axioms bank_step
#print axioms bank_descend
#print axioms EmptyUpdate.banks
#print axioms LazyJoin.banks
#print axioms bank_pool
#print axioms LazyJoin.poolBanks
end Alias29.U2752.HT3.Launch
