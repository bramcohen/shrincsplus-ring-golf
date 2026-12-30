import R9aDeep2752

/-! See R9aSeeks2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.RingRows.Twin.Cross
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

open Stores.RingMeta (Ordinary item header)
open Uniform2754.Calls (cap)
open Alias29.U2752.SignerLog.Scan (Seeded)
open Alias29.U2752.SignerLog.Scan.TargetStages (metadata_run SameLabels)
open LogCharge (AtClear after_rows blocks_price)
attribute [local irreducible] price

theorem fifthByte (old : Word) (c z : BitVec 8) :
    extractByte (replaceByte (replaceByte old 5 c) 6 z) 5 = c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [extractByte_getLsbD]
  interval_cases i <;>
    simp [replaceByte]

theorem readCap (r : Ordinary s t) (h : Caps s) (j : Nat) (hj : j ≤ 45) :
    degree t j = cap j := by
  have bound : cap j < 256 := by unfold cap; split_ifs <;> decide
  by_cases last : j = 45
  · subst j; rfl
  rw [degree, if_neg last]
  change (extractByte (t.getMem (Stores.RingMeta.slot j)) 5).toNat = _
  rw [r.saved j (by omega), item, Stores.RingMeta.packed, fifthByte, h j (by omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]


theorem fixedAt {entry : MachineState} (l : Entry d s) (r : Entry d t)
    (pos : t.getMem 4320 = s.getMem 4320) (seed : Seeded entry s) (other : Seeded entry t)
    (a : Ordinary s u) (b : Ordinary t v) : Fixed u v := by
  have agree (x : Word) (hx : x = 16 ∨ x = 24) : v.getMem x = u.getMem x := by
    refine (b.outside x ?_ ?_ ?_).trans ((other x hx).trans
      ((seed x hx).symm.trans (a.outside x ?_ ?_ ?_).symm))
    all_goals rcases hx with rfl|rfl <;> decide
  refine ⟨?_,b.pad.trans a.pad.symm,agree 16 (.inl rfl),agree 24 (.inr rfl),?_⟩
  · rw [a.head,b.head,header,header,pos]
  · intro k hk
    exact (readCap b r.caps k hk).trans (readCap a l.caps k hk).symm

open Alias29.U2752.SignerLog.Scan.TargetStages (RingFields)

def Admissible (d : ℕ) (s : MachineState) :=
  Legal d s ∧ (s.getByte (Stores.RingMeta.digitAt 45)).toNat ≤ 13

def HighKept (s u : MachineState) :=
  ∀ q : Word, 0x800000 ≤ q.toNat → u.getMem q = s.getMem q

theorem highKept {a b : MachineState} (lo : 4 ≤ d) (hi : d ≤ 6)
    (meta : Ordinary s a) (frame : Frame a b) (out : Row2.Output b t d) :
    HighKept s t := by
  intro q hq
  have cap := (Row2.height_bounds lo hi).2
  have last : t.getMem q = b.getMem q := by
    apply out.other
    intro write
    have := write.bounds cap
    omega
  refine last.trans ((frame q (by unfold Safe; omega)).trans (meta.outside q ?_ ?_ (by omega)))
  · rintro rfl; exact absurd hq (by decide)
  · rintro rfl; exact absurd hq (by decide)

structure ClearPair (h : Hash) (d : ℕ) (s t u v : MachineState) : Prop where
  left : Charge h s u (price d 44) 32853187
  right : Charge h t v (price d 44) 32853187
  l : AtClear d s u
  r : AtClear d t v
  labels : SameLabels d u v
  leftHigh : HighKept s u
  rightHigh : HighKept t v
  leftFields : Admissible d s → ∀ k, RingFields k u
  rightFields : Admissible d t → ∀ k, RingFields k v

theorem toClear (h : Hash) {entry : MachineState} (l : Entry d s) (r : Entry d t)
    (lo : 4 ≤ d) (hi : d ≤ 6) (pos : t.getMem 4320 = s.getMem 4320)
    (seed : Seeded entry s) (other : Seeded entry t) :
    ∃ u v, ClearPair h d s t u v := by
  obtain ⟨a,i,first⟩ := metadata_run l.pc h
  obtain ⟨b,j,second⟩ := metadata_run r.pc h
  have start := LogCharge.initial first.data l.state l.height lo hi
  have next := LogCharge.initial second.data r.state r.height lo hi
  have same := fixedAt l r pos seed other first.data second.data
  obtain ⟨x,y,rows⟩ := deepRows h start next first.data.entry second.data.entry same
  have left := rows.left
  have right := rows.right
  rw [blocks_price first.data l.caps 44 le_rfl] at left right
  obtain ⟨u,lu,cu,ou⟩ := after_rows h lo hi first left rows.pc rows.l rows.frame
  obtain ⟨v,rv,cv,ov⟩ := after_rows h lo hi second right rows.other rows.r rows.frame'
  refine ⟨u,v,lu,rv,cu,cv,rows.copied ou ov,
    highKept lo hi first.data rows.frame ou,highKept lo hi second.data rows.frame' ov,?_,?_⟩
  · intro good k
    have ok := coverage good.1 hi l.caps first.data
    have bytes := rows.bounded ⟨ok,lastDigit good.2 first.data,fun ne => (ne rfl).elim⟩
    exact bytes.copy.fields k ou.field ou.sibling
  · intro good k
    have ok := coverage good.1 hi r.caps second.data
    have bytes := rows.bounded' ⟨ok,lastDigit good.2 second.data,fun ne => (ne rfl).elim⟩
    exact bytes.copy.fields k ov.field ov.sibling

#print axioms fifthByte
#print axioms readCap
#print axioms fixedAt
#print axioms highKept
#print axioms toClear
end Alias29.U2752.Signer.Scan.RingRows.Twin.Cross
end
