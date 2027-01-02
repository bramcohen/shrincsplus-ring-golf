import HT3Matched2752

/-! Relate the ordered twin scan to original child-list data, and
read the newly written value and label after the END update. -/
namespace Alias29.U2752.HT3.Matched
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopHash
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

variable {b : Word} {s t u : MachineState} {m n i : Nat} {a : BitVec 256}

def old (s : MachineState) (i : Nat) := start s + BitVec.ofNat 64 (32*i)
def equal (s : MachineState) (a : BitVec 256) (i : Nat) :=
  s.getMem (old s i) = a.extractLsb' 0 64 ∧ s.getMem (old s i+8) = high a

theorem Table.old (h : Table s n m) (hi : i < n) :
    (Matched.old s i).toNat = (start s).toNat + 32*i := by
  have count := h.count
  have upper := h.space.dest.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  rw [Matched.old,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 32*i < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem Fresh.twin (f : Fresh s u a n m) (h : Table s n m) (hi : i < n) :
    TopTwins.Twin u (TopTwins.slot u i) ↔ equal s a i := by
  obtain ⟨v,data,pos,e⟩ := f.saved
  have base : TopTwins.slot u i = old s i := by rw [TopTwins.slot,f.cursor]; rfl
  have addr := h.old hi
  have count := h.count
  have upper := h.space.dest.hi
  have lo := h.before
  have node := h.space.nodeFrame.lo
  have small : MEMORY_BYTES < 2^64 := by decide
  have next : (old s i + 8).toNat = (old s i).toNat + 8 := by
    rw [BitVec.toNat_add_of_lt (by change (old s i).toNat + 8 < 2^64; omega)]; rfl
  rw [TopTwins.Twin,base,e.mem _ (.inl (by rw [pos]; omega)),
    e.mem _ (.inl (by rw [pos]; omega)),data.mem _ (.inr (by omega)),
    data.mem _ (.inr (by omega)),f.low,f.highWord,equal]

/-- The saved entry keeps both 64-bit values and both child pointers.
The label survives even when the high half of its word is replaced. -/
structure Record (s t : MachineState) (a : BitVec 256) (m : Nat) : Prop where
  lo : t.getMem (slot s) = a.extractLsb' 0 64
  hi : t.getMem (slot s+8) = high a
  left : extractWord32 (t.getMem (slot s+16)) 0 = (s.getReg .x17).truncate 32
  right : extractWord32 (t.getMem (slot s+16)) 1 = (s.getReg .x18).truncate 32
  label : (extractWord32 (t.getMem (slot s+24)) 0).toNat = a.toNat % 2^120 % m

def Twins (s t : MachineState) (a : BitVec 256) (n : Nat) :=
  ((∀ i < n, ¬ equal s a i) ∧ t.getReg .x26 = s.getReg .x26 ∧
    extractWord32 (t.getMem (slot s+24)) 1 = 0) ∨
  ∃ i < n, (∀ j < i, ¬ equal s a j) ∧ equal s a i ∧ t.getReg .x26 = 1 ∧
    extractWord32 (t.getMem (old s i+24)) 1 = 1 ∧
    extractWord32 (t.getMem (slot s+24)) 1 = 1

/-- The record and the first matching flag depend on the scan outcome,
independently of the final branch targets. -/
theorem Fresh.fields (h : Table s n m) (f : Fresh s u a n m)
    (scan : ∃ y, TopTwins.Outcome u y n ∧ t.getReg .x26 = y.getReg .x26 ∧
      ∀ p, p ≠ u.getReg .x4 → t.getMem p = y.getMem p) :
    Record s t a m ∧ Twins s t a n := by
  obtain ⟨v,data,pos,e⟩ := f.saved
  obtain ⟨y,result,x26,mem⟩ := scan
  have upper := h.space.dest.hi
  have sep := h.before
  have count := h.count
  have small : MEMORY_BYTES < 2^64 := by decide
  have position (d : Word) (hd : d.toNat ≤ 24) :
      (slot s + d).toNat = (slot s).toNat + d.toNat :=
    BitVec.toNat_add_of_lt (by omega)
  have d8 := position 8 (by decide)
  have d16 := position 16 (by decide)
  have d24 := position 24 (by decide)
  change (slot s + 8).toNat = (slot s).toNat + 8 at d8
  change (slot s + 16).toNat = (slot s).toNat + 16 at d16
  change (slot s + 24).toNat = (slot s).toNat + 24 at d24
  have store (p : Word) (ge : (slot s).toNat ≤ p.toNat) :
      t.getMem p = y.getMem p := mem p (by rw [f.frame]; intro eq; rw [eq] at ge; omega)
  have keep (p : Word) (lo : (slot s).toNat ≤ p.toNat) (hi : p.toNat < (slot s).toNat+24) :
      t.getMem p = u.getMem p := by
    rw [store p lo]
    rcases result with ⟨_,_,same⟩ | ⟨i,lt,_,_,_,mark⟩
    · exact same _
    · have addr := h.old lt
      have previous : (old s i+24).toNat = (old s i).toNat + 24 := by
        rw [BitVec.toNat_add_of_lt (by change (old s i).toNat + 24 < 2^64; omega)]; rfl
      have addrEq : TopTwins.slot u i = old s i := by rw [TopTwins.slot,f.cursor]; rfl
      rw [mark, f.record, addrEq,
        if_neg (by intro eq; rw [eq] at hi; omega)]
      rw [if_neg (by intro eq; rw [eq] at lo; omega)]
  have miss (k : Nat) (le : k ≤ n) (none : TopTwins.Miss u k) :
      ∀ i < k, ¬ equal s a i :=
    fun i hi eq => none i hi ((f.twin h (lt_of_lt_of_le hi le)).mpr eq)
  have lo := keep (slot s) le_rfl (by omega)
  have hi := keep (slot s + 8) (by omega) (by omega)
  have ptr := keep (slot s + 16) (by omega) (by omega)
  have edge := store (slot s + 24) (by omega)
  have bottom : extractWord32 (t.getMem (slot s+24)) 0 =
      extractWord32 (u.getMem (slot s+24)) 0 := by
    rw [edge]
    rcases result with ⟨_,_,same⟩ | ⟨_,_,_,_,_,mark⟩
    · rw [same]
    · rw [mark,f.record,if_pos rfl]
      exact (WordMem.extractWord32_replaceWord32_other _ _).2
  refine ⟨⟨by rw [lo,← pos,e.lo],by rw [hi,← pos,e.hi],
    by rw [ptr,← pos,e.left],by rw [ptr,← pos,e.right],by rw [bottom,← pos,e.label]⟩,?_⟩
  rcases result with ⟨none,reg,same⟩ | ⟨i,lt,none,hit,reg,mark⟩
  · exact .inl ⟨miss _ le_rfl none,
      ((x26.trans reg).trans (e.kept _ (by decide))).trans (data.regs _ (by decide)),
      by rw [edge,same,← pos,e.twin]⟩
  · have addr := h.old lt
    have previous : (old s i+24).toNat = (old s i).toNat + 24 := by
      rw [BitVec.toNat_add_of_lt (by change (old s i).toNat + 24 < 2^64; omega)]; rfl
    have addrEq : TopTwins.slot u i = old s i := by rw [TopTwins.slot,f.cursor]; rfl
    refine .inr ⟨i,lt,miss _ lt.le none,(f.twin h lt).mp hit,x26.trans reg,?_,?_⟩
    · rw [mem _ (by rw [f.frame]; intro eq; rw [eq] at previous; omega),
        mark,f.record,addrEq,if_neg (by intro eq; rw [eq] at previous; omega),if_pos rfl]
      exact (WordMem.extractWord32_replaceWord32_same _ _).2
    · rw [edge,mark,f.record,if_pos rfl]
      exact (WordMem.extractWord32_replaceWord32_same _ _).2

theorem Inserted.fields (h : Table s n m) (out : Inserted b s t a n m) :
    Record s t a m ∧ Twins s t a n := by
  obtain ⟨u,f,done⟩ := out.scan
  exact f.fields h done.scan

#print axioms Fresh.twin
#print axioms Inserted.fields
end Alias29.U2752.HT3.Matched
