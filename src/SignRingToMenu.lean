import SignRingRows2752
import SignRingRow2
import SignStoreRingLoop
import Uniform2754CallsTrace

/-! The ordinary ring from entry to menu clear. Its exact block count
uses the degree bytes read by the signer rather than a bound on each
individual byte. -/
namespace Alias29.U2752.Signer.Scan.RingRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Stores.RingMeta (Ordinary item capAt)
open Uniform2754.Calls (cap cost fixed Width)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1300000

variable {s t : MachineState} {d : Nat}

def Caps (s : MachineState) : Prop :=
  ∀ j, j < 45 → s.getByte (capAt j) = BitVec.ofNat 8 (cap j)

/-- The upper digit in byte six does not overwrite the cap in byte five. -/
private theorem cap_byte (old : Word) (c z : BitVec 8) :
    extractByte (replaceByte (replaceByte old 5 c) 6 z) 5 = c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [extractByte_getLsbD]
  interval_cases i <;>
    simp [replaceByte]

private theorem caps (r : Ordinary s t) (h : Caps s) (j : Nat) (hj : j ≤ 45) :
    degree t j = cap j := by
  have bound : cap j < 256 := by unfold cap; split_ifs <;> decide
  by_cases last : j = 45
  · subst j; rfl
  rw [degree, if_neg last]
  change (extractByte (t.getMem (Stores.RingMeta.slot j)) 5).toNat = _
  rw [r.saved j (by omega), item, Stores.RingMeta.packed, cap_byte, h j (by omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

def price (d : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => width d (k+2) * (1 + cap (k+2)) + price d k

theorem blocks_of_ordinary (r : Ordinary s t) (h : Caps s) (k : Nat) (hk : k ≤ 44) :
    blocks t d k = price d k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [blocks, caps r h _ (by omega), price, ih (by omega)]

theorem prices :
    price 4 44 = cost (fixed .w16) ∧ price 5 44 = cost (fixed .w32) ∧
      price 6 44 = cost (fixed .w64) := by decide +kernel

theorem start_of_ordinary (r : Ordinary s t) (state : s.getReg .x2 = 0x18d0)
    (ht : (s.getMem 4376).toNat = d) (lo : 4 ≤ d) (hi : d ≤ 6) :
    Start d 45 t := by
  have fresh := r.outside 4376 (by decide) (by decide) (.inl (by decide))
  refine ⟨⟨r.state.trans state, ⟨r.hash, r.input, r.len, r.result⟩,
    r.pointer, r.row, r.src, r.width, r.path, ?_, lo, hi⟩, r.dst⟩
  rw [fresh, ht]

private theorem safe_retry {a : Word} (ha : RetryWord a) : Safe a := by
  rcases ha with small|high
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Safe <;> decide
  · unfold Safe; omega

structure MenuReady (d : Nat) (s t : MachineState) : Prop where
  pc : t.pc = 0x6d8c
  state : t.getReg .x2 = 0x18d0
  height : (t.getMem 4376).toNat = d
  owners : t.getReg .x26 = BitVec.ofNat 64 (2^d)
  retry : ∀ a, RetryWord a → t.getMem a = s.getMem a
  history : ∀ a, Bitmap.Region a → t.getMem a = s.getMem a
  saved : ∀ a : Word, 0x18d0 ≤ a.toNat → a.toNat ≤ 0x1920 → t.getMem a = s.getMem a
  copies : ∃ u, Row2.Output u t d

/-- Words retained between visits. The copy of up to 512 labels
can occupy [0x44000,0x48000) inside the otherwise untouched low region. -/
def Storage (a : Word) : Prop :=
  (0x10000 ≤ a.toNat ∧ a.toNat < 0x44000) ∨
  (0x48000 ≤ a.toNat ∧ a.toNat < 0x58000) ∨ 0xff6000 ≤ a.toNat

/-- The ring copy also leaves every path triple in place. -/
def PathStorage (a : Word) : Prop :=
  Storage a ∨ (0x70d80 ≤ a.toNat ∧ a.toNat < 0x710e0)

/-- The first triple, lower marks, nonces and carries survive the ring.
The guard at 0x70018 and the sibling triples in [0x70060,0x70480)
belong to the row-2 output. -/
def InputStorage (a : Word) : Prop :=
  PathStorage a ∨ (0x70000 ≤ a.toNat ∧ a.toNat < 0x70018) ∨
    (0x70480 ≤ a.toNat ∧ a.toNat < 0x70d80)

private theorem copy_storage (out : Row2.Output s t d) (hi : d ≤ 6)
    (a : Word) (ha : InputStorage a) : t.getMem a = s.getMem a := by
  have cap : 8*2^d ≤ 512 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hi
    omega
  apply out.other
  intro w
  have := w.bounds cap
  unfold InputStorage PathStorage Storage at ha
  omega

theorem to_menu_inputs (h : Hash) (pc : s.pc = 0x69cc) (state : s.getReg .x2 = 0x18d0)
    (ht : (s.getMem 4376).toNat = d) (lo : 4 ≤ d) (hi : d ≤ 6) (data : Caps s) :
    ∃ t, Run h s t (price d 44) ∧ MenuReady d s t ∧
      (∀ a : Word, 4192 ≤ a.toNat → a.toNat < 5184 → t.getMem a = s.getMem a) ∧
      (∀ i, i < 46 → t.getMem (Stores.RingMeta.slot i) = item s i) ∧
      (∀ a, InputStorage a → t.getMem a = s.getMem a) := by
  obtain ⟨v,k,setup,_,_,r⟩ := Stores.RingMeta.to_ordinary pc
  obtain ⟨u,rows,here,out,frame⟩ := run h r.entry (start_of_ordinary r state ht lo hi)
  obtain ⟨work,aligned,bound⟩ := out.short
  obtain ⟨t,copy,result⟩ := Row2.run here out.state out.height lo hi work aligned bound
  rw [blocks_of_ordinary r data 44 le_rfl] at rows
  have path := ((Run.steps setup).trans rows).trans (.steps copy)
  simp only [Nat.zero_add, Nat.add_zero] at path
  have low (a : Word) (la : 4192 ≤ a.toNat) (ua : a.toNat < 5552) :
      t.getMem a = v.getMem a :=
    (result.keep hi a (.inr (.inr (by omega)))).trans (frame a (by unfold Safe; omega))
  refine ⟨t,path,⟨result.pc,result.state,?_,result.owners,?_,?_,?_,u,result⟩,?_,?_,?_⟩
  · rw [result.keep hi 4376 (Or.inr (Or.inr (by decide))), out.height]
  · intro a ha
    exact (result.keep hi a (.inl ha)).trans ((frame a (safe_retry ha)).trans (r.retry a ha))
  · intro a ha
    have ok : Safe a := by unfold Bitmap.Region at ha; unfold Safe; omega
    exact (result.keep hi a (.inr (.inl ha))).trans ((frame a ok).trans (r.history a ha))
  · intro a la ua
    have ne (v : Word) (lt : v.toNat < 0x18d0) : a ≠ v := by intro he; subst a; omega
    exact (result.keep hi a (.inr (.inr ua))).trans ((frame a (by unfold Safe; omega)).trans
      (r.outside a (ne _ (by decide)) (ne _ (by decide)) (.inr (by omega))))
  · intro a la ua
    refine (low a la (by omega)).trans (r.outside a ?_ ?_ (.inl ua))
    · rintro rfl; exact absurd la (by decide)
    · rintro rfl; exact absurd la (by decide)
  · intro i hi
    have := Stores.RingMeta.slot_nat hi
    exact (low _ (by omega) (by omega)).trans (r.saved i hi)
  · intro a ha
    refine (copy_storage result hi a ha).trans ((frame a ?_).trans (r.outside a ?_ ?_ ?_))
    · unfold InputStorage PathStorage Storage at ha; unfold Safe; omega
    · rintro rfl; exact absurd ha (by unfold InputStorage PathStorage Storage; decide)
    · rintro rfl; exact absurd ha (by unfold InputStorage PathStorage Storage; decide)
    · unfold InputStorage PathStorage Storage at ha; omega

theorem to_menu_path (h : Hash) (pc : s.pc = 0x69cc) (state : s.getReg .x2 = 0x18d0)
    (ht : (s.getMem 4376).toNat = d) (lo : 4 ≤ d) (hi : d ≤ 6) (data : Caps s) :
    ∃ t, Run h s t (price d 44) ∧ MenuReady d s t ∧
      (∀ a : Word, 4192 ≤ a.toNat → a.toNat < 5184 → t.getMem a = s.getMem a) ∧
      (∀ i, i < 46 → t.getMem (Stores.RingMeta.slot i) = item s i) ∧
      (∀ a, PathStorage a → t.getMem a = s.getMem a) := by
  obtain ⟨t,run,menu,fields,records,frame⟩ := to_menu_inputs h pc state ht lo hi data
  exact ⟨t,run,menu,fields,records,fun x hx => frame x (.inl hx)⟩

theorem to_menu_storage (h : Hash) (pc : s.pc = 0x69cc) (state : s.getReg .x2 = 0x18d0)
    (ht : (s.getMem 4376).toNat = d) (lo : 4 ≤ d) (hi : d ≤ 6) (data : Caps s) :
    ∃ t, Run h s t (price d 44) ∧ MenuReady d s t ∧
      (∀ a : Word, 4192 ≤ a.toNat → a.toNat < 5184 → t.getMem a = s.getMem a) ∧
      (∀ i, i < 46 → t.getMem (Stores.RingMeta.slot i) = item s i) ∧
      (∀ a, Storage a → t.getMem a = s.getMem a) := by
  obtain ⟨t,run,menu,fields,records,frame⟩ := to_menu_path h pc state ht lo hi data
  exact ⟨t,run,menu,fields,records,fun x hx => frame x (.inl hx)⟩

/-- The live decoder outputs and every packed metadata record are still
available after the alternating ring buffers and the final copy. -/
theorem to_menu_frame (h : Hash) (pc : s.pc = 0x69cc) (state : s.getReg .x2 = 0x18d0)
    (ht : (s.getMem 4376).toNat = d) (lo : 4 ≤ d) (hi : d ≤ 6) (data : Caps s) :
    ∃ t, Run h s t (price d 44) ∧ MenuReady d s t ∧
      (∀ a : Word, 4192 ≤ a.toNat → a.toNat < 5184 → t.getMem a = s.getMem a) ∧
      (∀ i, i < 46 → t.getMem (Stores.RingMeta.slot i) = item s i) := by
  obtain ⟨t,path,ready,fields,records,_⟩ := to_menu_storage h pc state ht lo hi data
  exact ⟨t,path,ready,fields,records⟩

theorem to_menu (h : Hash) (pc : s.pc = 0x69cc) (state : s.getReg .x2 = 0x18d0)
    (ht : (s.getMem 4376).toNat = d) (lo : 4 ≤ d) (hi : d ≤ 6) (data : Caps s) :
    ∃ t, Run h s t (price d 44) ∧ MenuReady d s t := by
  obtain ⟨t,path,ready,_⟩ := to_menu_frame h pc state ht lo hi data
  exact ⟨t,path,ready⟩

#print axioms to_menu_inputs
#print axioms to_menu_path
#print axioms to_menu_storage
#print axioms to_menu_frame
#print axioms to_menu
#print axioms prices
end Alias29.U2752.Signer.Scan.RingRows
