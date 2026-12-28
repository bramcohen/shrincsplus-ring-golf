import Uniform2754IncompleteAreaForwardSweepOK
import Uniform2754IncompleteAreaBlockGenerated
/-!
Passing sweeps over all the starts give the area unit total (docs/reduction/AreaBlocks2752.md, §5).

A side is the family of sweeps `s.side k` (`Uniform2754IncompleteAreaForwardSweep`): sweep `k` holds
the blocks anchored at `(k·S + b)·D`, `b < S`.  The start `y` lies in the block anchored at
`y/D·D`, whose table is `Sw.tab s (y/D·D)`.  `sideAt`: when sweep `y/D/S` passes its check, that
table satisfies `FwdOK` up to `y` with the block fee and its value at `y` is `s.val outs y`.
`areaSweepGenerated`: a left side (gap `L - 1`) and a right side (gap `L`) whose sweeps pass and
whose `billSum` is at most `N` bound the unit total by `N / scale²`, through `areaBlockGenerated`
with block length `s.L = L + D - 1`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {q t : ℕ}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout.Backward
open _root_.Uniform2754.SideEval _root_.Uniform2754.SideEval.Wide

/-- The table of the block anchored at `a`. -/
def Sw.tab (s : Fwd.Sweep) (a : ℕ) : ℕ → ℕ → ℕ := Sw.F (s.side (a/s.D/s.S)) (a/s.D % s.S)

theorem goodMk {s : Fwd.Sweep} (G : Sw.Good s) (k : ℕ) : Sw.Good (s.side k) where
  w17 := G.w17
  S0 := G.S0
  D0 := G.D0
  D16 := G.D16
  nr := G.nr
  L0 := G.L0
  lay := G.lay
  top := by show min _ 2048 - 1 < 2048; omega
  room := G.room
  rnd := G.rnd
  len := G.len
  bits := G.bits
  Q0 := G.Q0

theorem outIdx (P : ℕ → Bool) (f : ℕ → ℕ) (Y0 y T0 : ℕ)
    (hP : ∀ e ≤ T0, Y0 ≤ e → P e = true) :
    ∀ T ≤ T0, Y0 ≤ y → y ≤ T →
      (((List.range (T+1)).reverse.filter P).map f).getD (T - y) 0 = f y := by
  intro T
  induction T with
  | zero =>
    intro hT h1 h2
    obtain rfl : y = 0 := by omega
    simp [List.range_one,hP 0 hT h1]
  | succ T ih =>
    intro hT h1 h2
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.filter_cons_of_pos (hP _ hT (by omega)),List.map_cons]
    rcases Nat.lt_or_ge y (T+1) with h | h
    · rw [show T + 1 - y = (T - y) + 1 by omega,List.getD_cons_succ,ih (by omega) h1 (by omega)]
    · obtain rfl : y = T+1 := by omega
      simp

theorem sideAt {s : Fwd.Sweep} (G : Sw.Good s) {outs : ℕ → List ℕ} {K : ℕ}
    (chk : ∀ k < K, (s.side k).check (outs k) = true) {y : ℕ} (hy : y ≤ 2047)
    (hK : y/s.D/s.S < K) :
    FwdOK (areaFee s.m s.L s.h s.p s.Q s.I s.E (y/s.D*s.D)) (Sw.tab s (y/s.D*s.D)) s.g y s.scale ∧
      fwdOut (Sw.tab s (y/s.D*s.D)) s.scale y = s.val outs y := by
  have hD := G.D0
  have hS := G.S0
  have dy := Nat.div_add_mod y s.D
  have my := Nat.mod_lt y hD
  have e1 : y/s.D*s.D/s.D = y/s.D := Nat.mul_div_cancel _ hD
  unfold Sw.tab Fwd.Sweep.val
  rw [e1]
  generalize hqq : y/s.D = qq at dy hK ⊢
  have dm := Nat.div_add_mod qq s.S
  have hb : qq % s.S < s.S := Nat.mod_lt _ hS
  generalize hk : qq/s.S = k at dm hK ⊢
  generalize hbd : qq % s.S = b at dm hb ⊢
  obtain ⟨stat,ok,hout⟩ := checkSpec (chk k hK)
  have Gk := goodMk G k
  rw [mul_comm s.D qq] at dy
  have anc : (s.side k).Y0 + b*(s.side k).D = qq*s.D := by
    show k*s.S*s.D + b*s.D = qq*s.D
    calc k*s.S*s.D + b*s.D = (s.S*k + b)*s.D := by ring
      _ = qq*s.D := by rw [dm]
  have yEq : y = (k*s.S*s.D + b*s.D) + y % s.D := by
    have := anc
    change k*s.S*s.D + b*s.D = qq*s.D at this
    rw [this]
    omega
  have h3 : qq + 1 ≤ s.S*k + s.S := by omega
  have h4 : (qq+1)*s.D ≤ (s.S*k + s.S)*s.D := Nat.mul_le_mul_right _ h3
  have ylt : y < (s.side k).Y0 + s.S*s.D := by
    show y < k*s.S*s.D + s.S*s.D
    have e3 : (s.S*k + s.S)*s.D = k*s.S*s.D + s.S*s.D := by ring
    have e4 : (qq+1)*s.D = qq*s.D + s.D := by ring
    omega
  have ytop : y ≤ (s.side k).top := by
    show y ≤ min (k*s.S*s.D + s.S*s.D) 2048 - 1
    change y < k*s.S*s.D + s.S*s.D at ylt
    omega
  have hY0 : (s.side k).Y0 ≤ y := by
    show k*s.S*s.D ≤ y
    omega
  constructor
  · have F := sweepFwdOK Gk ok stat hb
    rw [anc] at F
    intro e r h1 h2 h3
    exact F e r h1 (h2.trans ytop) h3
  · have O := outEq Gk stat ok ytop hY0 ylt
    have hb' : (y - (s.side k).Y0)/(s.side k).D = b := by
      show (y - k*s.S*s.D)/s.D = b
      rw [show y - k*s.S*s.D = y % s.D + b*s.D by omega,Nat.add_mul_div_right _ _ hD,
        Nat.div_eq_of_lt my,zero_add]
    rw [hb'] at O
    rw [hout]
    rw [outIdx _ (Sw.outV (s.side k)) (s.side k).Y0 y (s.side k).top ?_ _ le_rfl hY0 ytop]
    · exact O.symm
    · intro e he1 he2
      have : e < (s.side k).Y0 + (s.side k).S*(s.side k).D := lt_of_le_of_lt he1 (by
        change (s.side k).top < (s.side k).Y0 + s.S*s.D
        have : 0 < s.S*s.D := Nat.mul_pos hS hD
        show min (k*s.S*s.D + s.S*s.D) 2048 - 1 < k*s.S*s.D + s.S*s.D
        omega)
      simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq]
      exact ⟨he2,this⟩

theorem iccSum (M : ℕ) (g : ℕ → ℕ) :
    ∑ y ∈ Icc (0:ℤ) (M:ℤ), g y.toNat = ∑ n ∈ range (M+1), g n := by
  refine sum_bij' (fun y _ => y.toNat) (fun n _ => (n:ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [mem_Icc] at hy
    simp only [mem_range]
    have := Int.toNat_of_nonneg hy.1
    omega
  · intro n hn
    simp only [mem_range] at hn
    simp only [mem_Icc]
    omega
  · intro y hy
    simp only [mem_Icc] at hy
    exact Int.toNat_of_nonneg hy.1
  · intro n _
    simp
  · intro y _
    rfl

theorem billEq (sL sR : Fwd.Sweep) (oL oR : ℕ → List ℕ) (L : ℕ) (n : ℕ) :
    sL.billSum sR oL oR L n = ∑ y ∈ range n, sL.val oL y * sR.val oR (2048-y-L) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fwd.Sweep.billSum,ih,sum_range_succ]

theorem goodG {s : Fwd.Sweep} (G : Sw.Good s) (g : ℕ) : Sw.Good { s with g := g } where
  w17 := G.w17
  S0 := G.S0
  D0 := G.D0
  D16 := G.D16
  nr := G.nr
  L0 := G.L0
  lay := G.lay
  top := G.top
  room := G.room
  rnd := G.rnd
  len := G.len
  bits := G.bits
  Q0 := G.Q0

/-- The area unit total from passing sweeps. -/
theorem areaSweepGenerated (q L : ℕ) (v : Tilt q t (Secondary.height t L) L) (R : Roots)
    (r : ℕ) (x : ℚ) (s : Fwd.Sweep) (oL oR : ℕ → List ℕ) (KL KR N : ℕ)
    (hl : 1 ≤ L) (hL : L ≤ 2048) (hx : 0 ≤ x) (G : Sw.Good s)
    (hh : s.h = Secondary.height t L) (hlen : L + s.D ≤ s.L + 1)
    (hI : ∀ j < 11, ∀ i < Secondary.height t L,
      layerFee (L:=L) v R r ((s.p:ℚ)/1000) x i 2 / 2^(11+i-j) ≤ (s.I j i : ℚ)/s.Q)
    (hE : ∀ j < 11, ∀ i < Secondary.height t L,
      layerFee (L:=L) v R r ((s.p:ℚ)/1000) x i 1 / 2^(11+i-j) ≤ (s.E j i : ℚ)/s.Q)
    (hEI : ∀ j < 11, ∀ i < Secondary.height t L, s.E j i ≤ s.I j i)
    (chkL : ∀ k < KL, ({ s with g := L-1 }.side k).check (oL k) = true)
    (chkR : ∀ k < KR, ({ s with g := L }.side k).check (oR k) = true)
    (covL : (2048-L)/s.D/s.S < KL) (covR : (2048-L)/s.D/s.S < KR)
    (bill : ({ s with g := L-1 } : Fwd.Sweep).billSum { s with g := L } oL oR L (2049-L) ≤ N) :
    unitTotal s.m q L ((s.p:ℚ)/1000) (spotBonus (L:=L) exactFollow v R r ((s.p:ℚ)/1000) x) ≤
      (N:ℚ)/(s.scale:ℚ)^2 := by
  have hD := G.D0
  have spos : 0 < s.scale := by unfold Fwd.Sweep.scale; positivity
  have cov (y : ℕ) (hy : y ≤ 2048 - L) : y/s.D/s.S ≤ (2048-L)/s.D/s.S :=
    Nat.div_le_div_right (Nat.div_le_div_right hy)
  have left (y : ℕ) (hy : y ≤ 2048 - L) :
      FwdOK (areaFee s.m s.L s.h s.p s.Q s.I s.E (y/s.D*s.D)) (Sw.tab { s with g := L-1 } (y/s.D*s.D))
        (L-1) y s.scale ∧
      fwdOut (Sw.tab { s with g := L-1 } (y/s.D*s.D)) s.scale y = ({ s with g := L-1 } : Fwd.Sweep).val oL y :=
    sideAt (goodG G (L-1)) chkL (y := y) (by omega) ((cov y hy).trans_lt covL)
  have right (y : ℕ) (hy : y ≤ 2048 - L) :
      FwdOK (areaFee s.m s.L s.h s.p s.Q s.I s.E (y/s.D*s.D)) (Sw.tab { s with g := L } (y/s.D*s.D))
        L y s.scale ∧
      fwdOut (Sw.tab { s with g := L } (y/s.D*s.D)) s.scale y = ({ s with g := L } : Fwd.Sweep).val oR y :=
    sideAt (goodG G L) chkR (y := y) (by omega) ((cov y hy).trans_lt covR)
  refine areaBlockGenerated s.m q L v R r s.p s.Q x s.I s.E s.scale ((N:ℚ)/(s.scale:ℚ)^2)
    (fun y => y/s.D*s.D) (fun _ => s.L) (Sw.tab { s with g := L-1 }) (Sw.tab { s with g := L })
    hl G.Q0 hx spos hI hE hEI ?_ ?_ ?_ ?_
  · intro y hy
    have dy := Nat.div_add_mod y s.D
    have my := Nat.mod_lt y hD
    rw [mul_comm] at dy
    refine ⟨by omega,by omega,fun i hi => ?_⟩
    have := G.lay i (by rw [hh]; exact hi)
    simp only [size]
    exact_mod_cast (show s.L*2^i+1 ≤ 2049 by omega)
  · intro y hy
    rw [← hh]
    exact (left y hy).1
  · intro y hy
    rw [← hh]
    exact (right y hy).1
  · have hs : (0:ℚ) < (s.scale:ℚ)^2 := by positivity
    rw [div_mul_cancel₀ _ hs.ne']
    let gg : ℕ → ℕ := fun n => fwdOut (Sw.tab { s with g := L-1 } (n/s.D*s.D)) s.scale n *
      fwdOut (Sw.tab { s with g := L } ((2048-n-L)/s.D*s.D)) s.scale (2048-n-L)
    have e1 : ∑ n ∈ range (2049-L), gg n = ∑ y ∈ range (2049-L),
        ({ s with g := L-1 } : Fwd.Sweep).val oL y * ({ s with g := L } : Fwd.Sweep).val oR (2048-y-L) := by
      refine sum_congr rfl fun y hy => ?_
      have hy' : y ≤ 2048 - L := by have := mem_range.mp hy; omega
      show fwdOut _ _ y * fwdOut _ _ (2048-y-L) = _
      rw [(left y hy').2,(right (2048-y-L) (by omega)).2]
    have e2 := iccSum (2048-L) gg
    rw [show 2048 - L + 1 = 2049 - L by omega] at e2
    rw [billEq] at bill
    have key : (∑ y ∈ Icc (0:ℤ) ((2048-L : ℕ):ℤ), gg y.toNat) ≤ N := by rw [e2,e1]; exact bill
    rw [show ((2048:ℤ) - (L:ℤ)) = ((2048-L : ℕ) : ℤ) by omega]
    exact Nat.cast_le.mpr key

#print axioms areaSweepGenerated

end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
