import SignLogRingShort2752
import SignRingToMenu

/-! The full charged ring segment to menu clear, preserving live
inputs and copy results. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.LogCharge
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Stores.RingMeta (Ordinary item capAt)
open Uniform2754.Calls (cap cost fixed Width exactCosts)
open Alias29.U2752.SignerLog.Scan.TargetStages (Metadata metadata_run)
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {s t : MachineState} {d : Nat}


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

-- SignLogOwnerActiveLabels2752.md
theorem degreeTwo (r : Ordinary s t) (h : Caps s) : degree t 2 < 64 := by
  rw [caps r h 2 (by decide)]
  decide

#print axioms degreeTwo

theorem blocks_price (r : Ordinary s t) (h : Caps s) (k : Nat) (hk : k ≤ 44) :
    blocks t d k = price d k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [blocks, caps r h _ (by omega), price, ih (by omega)]

theorem initial (r : Ordinary s t) (state : s.getReg .x2 = 0x18d0)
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


theorem price_bound (lo : 4 ≤ d) (hi : d ≤ 6) : price d 44 ≤ 807293 := by
  obtain ⟨a,b,c⟩ := prices
  obtain ⟨x,y,z,_⟩ := exactCosts
  rcases (show d = 4 ∨ d = 5 ∨ d = 6 by omega) with rfl|rfl|rfl <;> omega

structure AtClear (d : ℕ) (s t : MachineState) : Prop extends MenuReady d s t where
  fields : ∀ a : Word, 4192 ≤ a.toNat → a.toNat < 5184 → t.getMem a = s.getMem a
  records : ∀ i, i < 46 → t.getMem (Stores.RingMeta.slot i) = item s i
  storage : ∀ a, InputStorage a → t.getMem a = s.getMem a

attribute [local irreducible] price

theorem after_rows {v u : MachineState} {k : ℕ} (h : Hash) (lo : 4 ≤ d) (hi : d ≤ 6)
    (pre : Metadata h s v k) (rows : Charge h v u (price d 44) (allowance 44 (price d 44)))
    (here : u.pc = pc 218) (out : Start d 1 u) (frame : Frame v u) :
    ∃ t, Charge h s t (price d 44) 32853187 ∧ AtClear d s t ∧ Row2.Output u t d := by
  have r := pre.data
  have first : Charge h s v 0 k :=
    ⟨fun post ok => .steps pre.steps (.next ok),k,pre.prefixRun,by omega⟩
  obtain ⟨work,aligned,bound⟩ := out.short
  obtain ⟨t,copy,result⟩ := Row2.LogCharge.copy_run h here out.state out.height lo hi work aligned bound
  have path := (first.trans rows).trans copy
  rw [Nat.zero_add,Nat.add_zero] at path
  have budget : k + allowance 44 (price d 44) + (457+80*2^d) ≤ 32853187 := by
    have := pre.bound
    have := price_bound lo hi
    have := (Row2.height_bounds lo hi).2
    unfold allowance
    omega
  have low (a : Word) (la : 4192 ≤ a.toNat) (ua : a.toNat < 5552) :
      t.getMem a = v.getMem a :=
    (result.keep hi a (.inr (.inr (by omega)))).trans (frame a (by unfold Safe; omega))
  refine ⟨t,path.weaken budget,⟨⟨result.pc,result.state,?_,result.owners,?_,?_,?_,u,result⟩,?_,?_,?_⟩,result⟩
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

theorem to_clear (h : Hash) (pc : s.pc = 0x69cc) (state : s.getReg .x2 = 0x18d0)
    (ht : (s.getMem 4376).toNat = d) (lo : 4 ≤ d) (hi : d ≤ 6) (data : Caps s) :
    ∃ t, Charge h s t (price d 44) 32853187 ∧ AtClear d s t := by
  obtain ⟨v,k,pre⟩ := metadata_run pc h
  have r := pre.data
  obtain ⟨u,rows,here,out,frame⟩ := descend h 44 (by decide) (initial r state ht lo hi) r.entry
  rw [blocks_price r data 44 le_rfl] at rows
  obtain ⟨t,run,clear,_⟩ := after_rows h lo hi pre rows here out frame
  exact ⟨t,run,clear⟩


theorem ring_segment (h : Hash) (pc : s.pc = 0x69cc) (state : s.getReg .x2 = 0x18d0)
    (ht : (s.getMem 4376).toNat = d) (lo : 4 ≤ d) (hi : d ≤ 6) (data : Caps s) :
    FixedSegment SignerLog.image h (AtClear d s) s 807293 45051910 := by
  obtain ⟨t,path,ok⟩ := to_clear h pc state ht lo hi data
  exact (path.segment (AtClear d s) ok).weaken (price_bound lo hi) (by decide)

#print axioms cap_byte
#print axioms caps
#print axioms blocks_price
#print axioms initial
#print axioms safe_retry
#print axioms copy_storage
#print axioms price_bound
#print axioms after_rows
#print axioms to_clear
#print axioms ring_segment
end Alias29.U2752.Signer.Scan.RingRows.LogCharge
