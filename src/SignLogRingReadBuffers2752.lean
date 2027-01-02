import SignLogRingReadRaw2752

/-! See docs/reduction/SignLogRingRead2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Verifier.Unary (Node)
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2800000
variable {s t u v : MachineState} {h : Hash} {b n j i d : ℕ}

open LogCharge (source)

def loc (j i : ℕ) := source (w (buffer j)) i

def labelAt (s : MachineState) (j i : ℕ) := atWord s (loc j i)

theorem loc_eq (j i : ℕ) : loc j i = w (buffer j + 32*i) := by
  rw [loc,source,w_shl,w_add,show i * 2^5 = 32*i by omega]

theorem loc_bounds (j : ℕ) (hi : i < 2049) :
    0xa8000 ≤ (loc j i).toNat ∧ (loc j i).toNat < 0xc8040 := by
  rw [loc_eq,w,BitVec.toNat_ofNat,buffer]
  split <;> omega

theorem Wide.label (f : Wide s t) (j : ℕ) (hi : i < 2049) :
    labelAt t j i = labelAt s j i := by
  have bounds := loc_bounds j hi
  simp only [labelAt,atWord,f (loc j i) (by omega),
    f (loc j i+8) (by rw [BitVec.toNat_add]; omega),
    f (loc j i+16) (by rw [BitVec.toNat_add]; omega)]

theorem saveRead (l : Site d j i n s) :
    labelAt (save.res.toState s) j i = regs s := by
  have mem (x : Word) : (save.res.toState s).getMem x = painted s (s.getReg .x20) x := rfl
  simp [labelAt,atWord,loc,mem,at_source l,painted,regs]

theorem savedAway (l : Site d j i n s) (x : Word)
    (ne : ∀ a b : Word, a.toNat ≤ 16 → b.toNat ≤ 16 → x+a ≠ loc j i+b) :
    atWord (save.res.toState s) x = atWord s x := by
  have mem (y : Word) : (save.res.toState s).getMem y = painted s (loc j i) y := by
    rw [loc,← at_source l]
    rfl
  have side (a : Word) (ha : a.toNat ≤ 16) :
      (save.res.toState s).getMem (x+a) = s.getMem (x+a) := by
    rw [mem,painted,if_neg (ne a 16 ha (by decide)),if_neg (ne a 8 ha (by decide)),
      if_neg (ne a 0 ha (by decide))]
  have zero := side 0 (by decide)
  rw [BitVec.add_zero] at zero
  simp only [atWord,zero,side 8 (by decide),side 16 (by decide)]

theorem savedCell (l : Site d j i n s) (hi : i < 2049) {m : ℕ} (hm : m ≤ 46) :
    atWord (save.res.toState s) (cell m) = atWord s (cell m) := by
  apply savedAway l
  have lim := loc_bounds j hi
  intro a b ha hb e
  have h := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add,cell,w,BitVec.toNat_ofNat] at h
  omega

theorem savedLabel (l : Site d j i n s) (hi : i < 2049) {k c : ℕ} (hc : c < 2049)
    (away : (k = j ∧ c < i) ∨ k = j+1) :
    labelAt (save.res.toState s) k c = labelAt s k c := by
  apply savedAway l
  intro a b ha hb e
  have h := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add,loc_eq,w,BitVec.toNat_ofNat,buffer] at h
  split_ifs at h <;> omega

theorem ColumnWay.preserve (way : ColumnWay h d j i n s t) (hi : i < 2049)
    (pad : s.getMem 4112 = 0) {k c : ℕ} (hc : c < 2049)
    (away : (k = j ∧ c < i) ∨ k = j+1) : labelAt t k c = labelAt s k c := by
  obtain ⟨a,e,start,first,last,rfl,path⟩ := way.steps
  have wide : Wide s a := fun q hq => start.off q (by omega)
  exact (savedLabel (way.site.keep (first.trans last)) hi hc away).trans
    ((wide.trans (path pad).wide).label k hc)

#print axioms loc_eq
#print axioms loc_bounds
#print axioms Wide.label
#print axioms saveRead
#print axioms savedAway
#print axioms savedCell
#print axioms savedLabel
#print axioms ColumnWay.preserve
end Alias29.U2752.Signer.Scan.RingRows.Twin
