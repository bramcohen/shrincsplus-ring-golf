import TrioSites
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio.Joint (wire Wire)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
abbrev Triple := Fin 2049 × Fin 2049 × Fin 2049
abbrev Gaps := Fin 15 × Fin 15 × Fin 15
def checkpoints (g : Gaps) := 7 + g.1.val
def midPoint (g : Gaps) := checkpoints g + 11 + g.2.1.val
def latePoint (g : Gaps) := midPoint g + 11 + g.2.2.val
def validGap (g : Gaps) := latePoint g ≤ 43
def prefixNum (v : Wire) (t : ℕ) := v.val/2^(44-t)
def coord (v : Wire) (t : ℕ) : Fin 2049 :=
  ⟨prefixNum v t%2049,Nat.mod_lt _ (by decide)⟩
def triple (g : Gaps) (v : Wire) : Triple :=
  (coord v (checkpoints g),coord v (midPoint g),coord v (latePoint g))
theorem physicalPoint (p : Path) (r d : ℕ) (hr : r<14) (hd : d < width 16 r) :
    pos 16 (tag p 0) r d = (coord (wire p) (Trio.Joint.offset r+d)).val :=
  Trio.Joint.actual p r d hr hd

def leftover (g : Gaps) := 44-latePoint g
abbrev Extra (g : Gaps) := Fin (2^g.1.val) × Fin (2^g.2.1.val) × Fin (2^g.2.2.val) × Fin (2^leftover g)
theorem sizeExtra (g : Gaps) (h : validGap g) : Fintype.card (Extra g) = 2^15 := by
  simp only [Extra,Fintype.card_prod,Fintype.card_fin,←pow_add]
  congr 1
  unfold validGap latePoint midPoint checkpoints at h
  unfold leftover latePoint midPoint checkpoints
  omega

def extra (g : Gaps) (v : Wire) : Extra g :=
  (⟨prefixNum v (checkpoints g)/2048,by
    rw [prefixNum,Nat.div_div_eq_div_mul]
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    have e : 2^g.1.val*(2^(44-checkpoints g)*2048) = (16:ℕ)*2^44 := by
      rw [←mul_assoc,←pow_add,show g.1.val+(44-checkpoints g)=37 by unfold checkpoints; omega]
      decide
    rw [e]
    exact v.isLt⟩,
   ⟨prefixNum v (midPoint g)/2048%2^g.2.1.val,Nat.mod_lt _ (by positivity)⟩,
   ⟨prefixNum v (latePoint g)/2048%2^g.2.2.val,Nat.mod_lt _ (by positivity)⟩,
   ⟨v.val%2^leftover g,Nat.mod_lt _ (by positivity)⟩)

private theorem nextPoint (v : Wire) (t n : ℕ) (ht : t+11+n ≤ 44) :
    prefixNum v (t+11+n)/2048/2^n = prefixNum v t := by
  unfold prefixNum
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,show 2048=(2:ℕ)^11 by decide,←pow_add,←pow_add,
    show 44-(t+11+n)+(11+n)=44-t by omega]

private theorem recoverTail {x y n : ℕ} (he : x/n=y/n) (hm : x%n=y%n) : x=y :=
  (Nat.div_add_mod x n).symm.trans (by rw [he,hm,Nat.div_add_mod])
private theorem recoverChunk {x y : ℕ} (he : x/2048=y/2048) (hm : x%2049=y%2049) : x=y := by omega

theorem tripleInj (g : Gaps) (hg : validGap g) (v w : Wire)
    (h : triple g v = triple g w) (e : extra g v = extra g w) : v=w := by
  simp only [triple,coord,Prod.mk.injEq,Fin.mk.injEq] at h
  simp only [extra,Prod.mk.injEq,Fin.mk.injEq] at e
  have a := recoverChunk e.1 h.1
  have hm : midPoint g ≤ 44 := by unfold validGap latePoint at hg; omega
  have b : prefixNum v (midPoint g) = prefixNum w (midPoint g) := by
    refine recoverChunk (recoverTail ?_ e.2.1) h.2.1
    unfold midPoint
    rw [nextPoint _ _ _ hm,nextPoint _ _ _ hm,a]
  have hl : latePoint g ≤ 44 := hg.trans (by decide)
  have c : prefixNum v (latePoint g) = prefixNum w (latePoint g) := by
    refine recoverChunk (recoverTail ?_ e.2.2.1) h.2.2
    unfold latePoint
    rw [nextPoint _ _ _ hl,nextPoint _ _ _ hl,b]
  exact Fin.ext (recoverTail c e.2.2.2)

theorem tripleAtom (g : Gaps) (hg : validGap g) (j : Triple) :
    umean Path (fun v => if triple g (wire v)=j then 1 else 0) ≤ 1/2^33 := by
  rw [Trio.Joint.aliasLaw (fun v => if triple g v=j then 1 else 0),umean,Fintype.card_fin]
  simp only [sum_boole,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have ct : (univ.filter (fun v => triple g v=j)).card ≤ 2^15 := by
    apply le_trans _ (sizeExtra g hg).le
    apply card_le_card_of_injOn (extra g) (fun _ _ => mem_univ _)
    intro x hx y hy e
    exact tripleInj g hg x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e
  apply (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr ct) (by positivity : (0:ℚ) ≤ 16*2^44)).trans
  norm_num
#print axioms tripleAtom
end
end Short2755.Primary.TrioCross
