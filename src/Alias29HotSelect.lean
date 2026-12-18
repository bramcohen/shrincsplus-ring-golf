import Alias29HotBridge
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Alias29.Digest
set_option maxHeartbeats 80000
set_option maxRecDepth 2500
structure Filter where
  lo : Fin 108098
  hi : Fin 108098
  disabled : Fin 412 → Bool
  filled : Fin 412 → Fin 512 → Bool
def Filter.target (f : Filter) (r : Fin 412) := if r.val < 256 then f.lo else f.hi
def Filter.eligible (f : Filter) (r : Fin 412) (y : Fin 512) (m : Fin 108098) : Bool :=
  if m != f.target r then false else if f.disabled r then false else !f.filled r y
def Filter.pick (f : Filter) (a : Answer) : Bool :=
  if h : good (limbs a) then
    let p := layout ⟨a,h⟩
    f.eligible p.1.2.2.2 p.1.2.2.1 p.2.2.2.2.1
  else false
def Matches (s : MachineState) (f : Filter) :=
  s.getReg .x23 = BitVec.ofNat 64 f.lo.val ∧ s.getReg .x22 = BitVec.ofNat 64 f.hi.val ∧
  (∀ r, f.disabled r = (forbidden s 393216 (BitVec.ofNat 64 r.val) != 0)) ∧
  (∀ r y, f.filled r y = (forbidden s 397312 (BitVec.ofNat 64 (512*r.val+y.val)) != 0))

theorem toNat_of_fin {n : Nat} (h : n ≤ 2^64) (x : Fin n) : (BitVec.ofNat 64 x.val).toNat = x.val := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lt_of_lt_of_le x.isLt h)]

theorem slotIndex (r : Fin 412) (y : Fin 512) (w : Word) (hw : w.toNat / 512 % 512 = y.val) :
    slot (BitVec.ofNat 64 r.val) w = BitVec.ofNat 64 (512*r.val + y.val) := by
  have hl : ((w >>> (9 : Nat)) &&& 511).toNat = y.val := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    exact (Nat.and_two_pow_sub_one_eq_mod _ 9).trans hw
  apply BitVec.eq_of_toNat_eq
  unfold slot
  rw [BitVec.toNat_or,hl,BitVec.toNat_shiftLeft,toNat_of_fin (by decide)]
  have q : r.val <<< 9 < 2^64 := by rw [Nat.shiftLeft_eq]; omega
  rw [Nat.mod_eq_of_lt q,←Nat.shiftLeft_add_eq_or_of_lt (i:=9) y.isLt,
      Nat.shiftLeft_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 512*r.val+y.val < 2^64 by omega),
      Nat.mul_comm r.val]

theorem wordEq (a b : Word) : a = b ↔ a.toNat = b.toNat :=
  ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩
theorem isZero (a : Word) : (!(a != 0)) = decide (a = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem markNe (a b : Fin 108098) : (BitVec.ofNat 64 a.val != BitVec.ofNat 64 b.val) = (a != b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, ne_eq, wordEq, toNat_of_fin (by decide : 108098 ≤ 2^64), Fin.ext_iff]

theorem hit_filter {s : MachineState} {f : Filter} (hm : Matches s f)
    (r : Fin 412) (y : Fin 512) (m : Fin 108098) (w : Word) (hw : w.toNat / 512 % 512 = y.val) :
    hit s (BitVec.ofNat 64 r.val) w (BitVec.ofNat 64 m.val) = f.eligible r y m := by
  obtain ⟨hlo,hhi,hd,hp⟩ := hm
  have htest : ((BitVec.ofNat 64 r.val >>> (8 : Nat)) != 0) = true ↔ ¬r.val < 256 := by
    rw [bne_iff_ne,ne_eq,wordEq,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,toNat_of_fin (by decide)]
    change ¬r.val / 256 = 0 ↔ _
    omega
  unfold hit clearPair Filter.eligible Filter.target
  rw [hlo,hhi,hd,hp,slotIndex _ _ w hw,isZero]
  simp only [htest, markNe, bne_iff_ne]
  by_cases h : r.val < 256 <;> simp [h]

theorem select {s : MachineState} {f : Filter} (hr : Ready s) (hc : Consts s)
    (ht : Table s) (hm : Matches s f) (a : BitVec 256) : picks s a = f.pick (answer a) := by
  apply Bool.eq_iff_iff.mpr
  rw [digestGate _ hc]
  unfold Filter.pick
  split
  · rename_i h
    rw [and_iff_right h,digestHit _ hr hc ht a h]
    have hy : (xraw a).toNat / 512 % 512 = (layout ⟨answer a,h⟩).1.2.2.1.val :=
      (congrArg (fun k => k/512%512) (xraw_nat a)).trans (slot_layout ⟨answer a,h⟩).symm
    exact iff_of_eq (congrArg (· = true) (hit_filter hm _ _ _ _ hy))
  · rename_i h
    simp only [h,false_and,Bool.false_eq_true]
#print axioms select

theorem selectedRun (n : Nat) (s : MachineState) (f : Filter)
    (hr : Ready s) (hh : Header s) (hc : Consts s) (ht : Table s) (hm : Matches s f)
    (pos : 0 < n) (he : (s.getReg .x18).toNat+n = (s.getReg .x19).toNat) :
    ShrincsGolfCandidate.S2795.Machine.Base.SimRun Sign.image s
      (scan (message s) (fun a => f.pick (answer a)) n (s.getReg .x18)) (119*n)
      (fun t o c => Settled n s t c ∧ o = observe t) := by
  have h := scanner n s hr hh pos he
  rw [show picks s = (fun a => f.pick (answer a)) from funext (select hr hc ht hm)] at h
  exact h
#print axioms selectedRun
end Alias29.Images.Hot
