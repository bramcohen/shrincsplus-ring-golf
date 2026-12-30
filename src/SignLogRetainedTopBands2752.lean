import SignLogRetainedTopRoute2752

/-! See SignLogRetainedTopRoute2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open PathWire (profile topCount)
open Uniform2752.Digest (Place layout)
open Verifier.Descriptors (profileIndex)
open Verifier.Reference.Selected (leafWord)
open Verifier.PathBudget (width start repeats leafIndex treeKind shallow cutoff)
open SignerLog.HT3Walk (WalkCopy savedValue savedHeader savedTag)
open SignerLog.HT3Clear (TopStart)
variable {x : Paid} {d w z s i a t : MachineState} {r : Retained x d w z s i}
  {p : Place} {K : Fin 4} {m j : Nat}

open Alias29.U2752.LogHeap.Logical.Traverse (stepDirection)

def topPathMod (K : Fin 4) (m : Nat) :=
  Wire.pathMod K ⟨((Verifier.PathBudget.start K 4).val + m)%36,Nat.mod_lt _ (by decide)⟩

def parentHeader (K : Fin 4) (m i : Nat) : Word :=
  (treeKind 3 ||| (BitVec.ofNat 64 i <<< 16)) |||
    ((BitVec.ofNat 64 (shallow K 3 + 1) + BitVec.ofNat 64 m) <<< 28)

-- RetainedFirstBandCost2752.md
private theorem firstJoinWord (x y : Word) (d : ℕ) (lo : x.toNat < 2^d)
    (hi : y.toNat * 2^d < 2^64) :
    (x ||| (y <<< d)).toNat = x.toNat + y.toNat * 2^d := by
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; exact hi),
    ShrincsGolfCandidate.S2795.Machine.Base.nat_lor_eq_add_of_shift lo]

private theorem firstMergeWord (x y z : Word) (hx : x.toNat < 1024) (hy : y.toNat < 10)
    (hz : z.toNat < 65536) :
    ((x <<< (16 : ℕ)) ||| (y <<< (28 : ℕ)) ||| z).toNat =
      z.toNat + 65536*x.toNat + 2^28*y.toNat := by
  rw [BitVec.or_assoc,BitVec.or_comm (y <<< (28 : ℕ)),← BitVec.or_assoc,
    BitVec.or_comm (x <<< (16 : ℕ))]
  have e := firstJoinWord z x 16 hz (by omega)
  rw [firstJoinWord (z ||| (x <<< (16 : ℕ))) y 28 (by rw [e]; omega) (by omega),e]
  omega

#print axioms firstJoinWord
#print axioms firstMergeWord

-- RetainedFrameFields2752.md
private theorem frameFields {j d e : Nat} (lo : 2^d ≤ j) (up : j < 2^(d+1))
    (depth : d + e = 8) :
    Alias29.U2752.HT3.Frames.w j - Alias29.U2752.HT3.Frames.origin j =
      BitVec.ofNat 64 (j - 2^d) ∧ Alias29.U2752.HT3.Frames.level j = BitVec.ofNat 64 e := by
  have lg : j.log2 = d := (Nat.log2_eq_iff
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos d) lo))).2 ⟨lo,up⟩
  have cancel {a b c : Nat} (sum : c + b = a) :
      BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 c := by
    rw [← sum,BitVec.ofNat_add,BitVec.add_sub_cancel]
  rw [Alias29.U2752.HT3.Frames.origin,Alias29.U2752.HT3.Frames.level,lg]
  exact ⟨cancel (Nat.sub_add_cancel lo),cancel ((Nat.add_comm e d).trans depth)⟩

#print axioms frameFields

private theorem firstAtDepth {j d i e : Nat} (hi : j < 412)
    (lo : 2^d ≤ j) (up : j < 2^(d+1)) (off : j - 2^d = i)
    (depth : d + e = 8) (small : e ≤ 1) :
    savedHeader j = mergeHeader 2 3 i e := by
  obtain ⟨index,level⟩ := frameFields lo up depth
  rw [off] at index
  have bound := Nat.lt_of_le_of_lt (Nat.sub_le j (2^d)) hi
  rw [off] at bound
  have idx : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt
    (Nat.lt_trans bound (by decide : 412 < 2^64))
  have lev : (BitVec.ofNat 64 e).toNat = e := Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt small (by decide : 1 < 2^64))
  have code : 12800 + 65536*i + 2^28*e < 2^40 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 65536 (Nat.le_of_lt bound)) 12800)
      (Nat.mul_le_mul_left (2^28) small)) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [savedHeader,Alias29.U2752.HT3.Frames.header,if_pos hi,index,level,
    firstMergeWord (BitVec.ofNat 64 i) (BitVec.ofNat 64 e) 0x3200
      (by rw [idx]; exact Nat.lt_trans bound (by decide))
      (by rw [lev]; exact Nat.lt_of_le_of_lt small (by decide)) (by decide),idx,lev,
    show (0x3200 : Word).toNat = 12800 from rfl,mergeHeader,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans bound (by decide : 412 < 4096)),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small (by decide : 1 < 32)),
    Nat.mul_comm i,Nat.mul_comm e]
  change _ = ((12800 + 65536*i + 2^28*e) % 2^40) % 2^64
  rw [Nat.mod_eq_of_lt code,Nat.mod_eq_of_lt (Nat.lt_trans code (by decide))]

#print axioms firstAtDepth
theorem firstTopBand : ∀ f : Fin 412,
    savedHeader (HT3.node f.val 1) =
      mergeHeader 2 3 (HT3.key f.val / 2) (if f.val < 312 then 0 else 1) := by
  intro f
  have bound := f.isLt
  unfold HT3.node HT3.leaf HT3.key
  by_cases deep : f.val < 312
  · simp only [if_pos deep]
    apply firstAtDepth (d := 8) <;> omega
  · simp only [if_neg deep]
    apply firstAtDepth (d := 7) <;> omega

-- See SignLogRetainedBandIntervals2752.md.
private abbrev NoCut (L U : Nat) : Prop :=
  (U < 2 ∨ 2 ≤ L) ∧ (U < 4 ∨ 4 ≤ L) ∧ (U < 8 ∨ 8 ≤ L) ∧
  (U < 16 ∨ 16 ≤ L) ∧ (U < 32 ∨ 32 ≤ L) ∧ (U < 64 ∨ 64 ≤ L) ∧
  (U < 103 ∨ 103 ≤ L) ∧ (U < 128 ∨ 128 ≤ L) ∧ (U < 206 ∨ 206 ≤ L) ∧
  (U < 256 ∨ 256 ≤ L)

private theorem sameTopRow {L U j : Nat} (lo : L ≤ j) (up : j ≤ U) (cuts : NoCut L U) :
    Uniform2752.Top.row j = Uniform2752.Top.row L := by
  have eq {c : Nat} (safe : U < c ∨ c ≤ L) : j < c ↔ L < c := by omega
  obtain ⟨a,b,c,d,e,f,g,h,i,k⟩ := cuts
  simp only [Uniform2752.Top.row,eq a,eq b,eq c,eq d,eq e,eq f,eq g,eq h,eq i,eq k]

private theorem topRanges (K : Fin 4) : ∀ m : Fin 7, m.val < topCount K →
    let L := topLow K / 2^(m.val+2)
    let U := topHigh K / 2^(m.val+2)
    let d := topCount K - m.val
    2^d ≤ L ∧ L ≤ U ∧ U < 2^(d+1) ∧ U < 412 ∧ d + (shallow K 3 + 1 + m.val) = 8 ∧
      Alias29.U2752.HT3.Frames.modulus L = topPathMod K m.val ∧ NoCut L U := by
  fin_cases K <;> decide +kernel

private theorem topAtDepth {j d m : Nat} {K : Fin 4} (lo : 2^d ≤ j)
    (up : j < 2^(d+1)) (cap : j < 412) (depth : d + (shallow K 3 + 1 + m) = 8) :
    savedHeader j = parentHeader K m (j - 2^d) := by
  obtain ⟨idx,lev⟩ := frameFields lo up depth
  rw [savedHeader,Alias29.U2752.HT3.Frames.header,if_pos cap,idx,lev,
    show BitVec.ofNat 64 (shallow K 3 + 1 + m) =
      BitVec.ofNat 64 (shallow K 3 + 1) + BitVec.ofNat 64 m from BitVec.ofNat_add ..,
    show (0x3200 : Word) = treeKind 3 from rfl,parentHeader,
    BitVec.or_comm _ (treeKind _),BitVec.or_assoc]

theorem topBands (K : Fin 4) : ∀ m : Fin 7, m.val < topCount K →
    ∀ j : Fin (topHigh K / 2^(m.val+2) + 1), topLow K / 2^(m.val+2) ≤ j.val →
      savedHeader j.val = parentHeader K m.val (j.val - 2^(topCount K-m.val)) ∧
      Alias29.U2752.HT3.Frames.modulus j.val = topPathMod K m.val := by
  intro m hm j lo
  obtain ⟨low,_,high,cap,depth,modL,cuts⟩ := topRanges K m hm
  have up := Nat.le_of_lt_succ j.isLt
  refine ⟨topAtDepth (low.trans lo) (lt_of_le_of_lt up high)
    (lt_of_le_of_lt up cap) depth,?_⟩
  rw [← modL,Alias29.U2752.HT3.Frames.modulus,Alias29.U2752.HT3.Frames.modulus,
    if_pos (lt_of_le_of_lt up cap),if_pos (lt_of_le_of_lt (lo.trans up) cap),
    sameTopRow lo up cuts]

#print axioms sameTopRow
#print axioms topRanges
#print axioms topAtDepth

theorem topParentBand (p : Place) (lt : m < topCount (profile p)) :
    let j := HT3.node p.2.2.2.val (m+2)
    savedHeader j = parentHeader (profile p) m (HT3.key p.2.2.2.val / 2^(m+2)) ∧
      Alias29.U2752.HT3.Frames.modulus j = topPathMod (profile p) m := by
  have cap := (topCounts (profile p)).2.2.1
  obtain ⟨lo,hi⟩ := topInterval p
  have bound : HT3.node p.2.2.2.val (m+2) ≤ topHigh (profile p) / 2^(m+2) := Nat.div_le_div_right hi
  rw [← topParentOffset p lt]
  exact topBands (profile p) ⟨m,by omega⟩ lt
    ⟨HT3.node p.2.2.2.val (m+2),Nat.lt_succ_of_le bound⟩ (Nat.div_le_div_right lo)

theorem topKeyShift (p : Place) (j : Nat) :
    HT3.word (HT3.key p.2.2.2.val) >>> j =
      BitVec.ofNat 64 (HT3.key p.2.2.2.val / 2^j) := by
  have small : HT3.key p.2.2.2.val < 2^64 := by
    have := p.2.2.2.isLt
    unfold HT3.key
    split <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,HT3.word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
    Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (lt_of_le_of_lt (Nat.div_le_self _ _) small)]

theorem Retained.topFold (r : Retained x d w z s i) (lt : m < topCount (profile x.p)) :
    savedHeader (HT3.node x.p.2.2.2.val (m+2)) =
      foldHeader (treeKind 3) (r.dirAt 3 >>> m)
        (BitVec.ofNat 64 (shallow (profileIndex r.a) 3 + 1) + BitVec.ofNat 64 m) := by
  rw [(topParentBand x.p lt).1,foldHeader,Retained.dirAt,r.topKey,r.idx,
    stepDirection,shiftStep,topKeyShift]
  rfl

theorem Retained.topFirstHeader (r : Retained x d w z s i) :
    savedHeader (HT3.node x.p.2.2.2.val 1) =
      mergeHeader 2 3 ((leafIndex 3 (leafWord r.a 3)).toNat / 2)
        (shallow (profileIndex r.a) 3) := by
  have small : HT3.key x.p.2.2.2.val < 2^64 := by
    have := x.p.2.2.2.isLt
    unfold HT3.key
    split <;> omega
  rw [firstTopBand x.p.2.2.2,r.topKey,HT3.word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
    r.idx,(topCounts (profile x.p)).2.2.2]
  unfold profile Stores.profileNumber
  split_ifs <;> rfl

#print axioms firstTopBand
#print axioms topBands
#print axioms topParentBand
#print axioms topKeyShift
#print axioms Retained.topFold
#print axioms Retained.topFirstHeader
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
