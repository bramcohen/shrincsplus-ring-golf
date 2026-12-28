import Uniform2754IncompleteAreaForwardUnits
import Uniform2754IncompleteAreaForwardPack
import Uniform2754IncompleteAreaForwardBill
import Uniform2754IncompleteAreaFee
/-!
A passing sweep of `Uniform2754IncompleteAreaForwardSweep` gives the forward tables of its blocks.

`Sw.F s b`: the table of block `b`, digit `(r - lo e)·S + b` of the fee row of tile `e` (`Sw.cost`).
`runRows`: the rows of the sweep are `Sw.row` of the positions, newest first.  `readVec`: a row read
at a cut is the vector of the values entering from its position (`fwdIn`).  `XVec`: the packed input
of tile `e` is the vector of `fwdIn` over its previous positions.  `sweepFwdOK`: when the sweep
passes, `FwdOK` holds for block `b` with the fee of `areaFee` anchored at `Y0 + b·D`, up to `top`.
`sweepOut`: the outputs are `fwdOut` of the tables at the stops of their blocks.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout.Backward
open _root_.Uniform2754.SideEval _root_.Uniform2754.SideEval.Wide

namespace Sw
variable (s : Fwd.Sweep)

def lo (e : ℕ) := _root_.Uniform2754.SideEval.start e - s.g
def n (e : ℕ) := e - Sw.lo s e
def X (e : ℕ) := s.gather (Sw.lo s e) (Sw.n s e) (s.run e).rows 0
def cost (e : ℕ) := s.costRow e (Sw.n s e) (Sw.X s e)
def C (e : ℕ) := s.prefixSums (Sw.n s e) (Sw.cost s e)
def row (e : ℕ) : Fwd.Row := ⟨e, Sw.lo s e, s.entry (Sw.n s e - 1) (Sw.C s e), Sw.C s e⟩

/-- The table of block `b`. -/
def F (b e r : ℕ) : ℕ :=
  if Sw.lo s e ≤ r ∧ r < e then Wide.digit s.w ((r - Sw.lo s e)*s.S + b) (Sw.cost s e) else 0

/-- The checks of tile `e`. -/
def Guards (e : ℕ) : Prop :=
  Fwd.guardL s.w (Sw.n s e*s.S) s.work (Sw.X s e) = true ∧
  Fwd.guardL s.w s.S s.len (s.unitsAt e) = true ∧
  (s.coef e).1 + (s.coef e).2*(2^s.len-1) ≤ 2^(s.shift+10)

def outV (e : ℕ) : ℕ :=
  cond (Nat.beq e 0) s.scale 0 + (((s.entry (Sw.n s e - 1) (Sw.C s e)) >>> (((e-s.Y0)/s.D)*s.w)) &&&
    (2^s.w-1))

/-- The parameter bounds. -/
structure Good : Prop where
  w17 : 17 ≤ s.w
  S0 : 0 < s.S
  D0 : 0 < s.D
  D16 : s.D ≤ 16
  nr : s.D*s.NR ≤ 4098
  L0 : 0 < s.L
  lay : ∀ i < s.h, s.L*2^i ≤ 2048
  top : s.top < 2048
  room : s.work + 22 ≤ s.w
  rnd : s.work + 10 + s.shift ≤ s.w
  len : s.len ≤ s.w
  bits : s.bits ≤ s.work
  Q0 : 0 < s.Q

end Sw


theorem runRows (s : Fwd.Sweep) (k : ℕ) : (s.run k).rows = (List.range k).reverse.map (Sw.row s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.map_cons,←ih]
    rfl

theorem runOk (s : Fwd.Sweep) (k : ℕ) (h : (s.run k).ok = true) : ∀ e < k, Sw.Guards s e := by
  induction k with
  | zero => intro e he; omega
  | succ k ih =>
    have h' : ((((s.run k).ok && Fwd.guardL s.w (Sw.n s k*s.S) s.work (Sw.X s k)) &&
        Fwd.guardL s.w s.S s.len (s.unitsAt k)) &&
        Nat.ble ((s.coef k).1 + (s.coef k).2*(2^s.len-1)) (2^(s.shift+10))) = true := h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨⟨h0,g1⟩,g2⟩,g3⟩ := h'
    intro e he
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | he
    · exact ih h0 e he
    · subst he
      exact ⟨g1,g2,Nat.ble_eq.mp g3⟩

theorem runOut (s : Fwd.Sweep) (k : ℕ) : (s.run k).out =
    ((List.range k).reverse.filter (fun e => Nat.ble s.Y0 e && Nat.blt e (s.Y0+s.S*s.D))).map
      (Sw.outV s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.filter_cons]
    change cond (Nat.ble s.Y0 k && Nat.blt k (s.Y0+s.S*s.D)) (Sw.outV s k :: (s.run k).out)
      (s.run k).out = _
    cases (Nat.ble s.Y0 k && Nat.blt k (s.Y0+s.S*s.D)) <;> simp [ih]

/-! ### Rows -/

section
variable {s : Fwd.Sweep} (G : Sw.Good s)
include G

theorem guardX {e : ℕ} (g : Sw.Guards s e) :
    Sw.X s e < 2^(Sw.n s e*s.S*s.w) ∧ Wide.Below s.w (2^s.work) (Sw.X s e) :=
  (_root_.Uniform2754.SideEval.Wide.guardIff (by have := G.w17; omega)
    (by have := G.room; omega)).mp g.1

theorem guardU {e : ℕ} (g : Sw.Guards s e) : Wide.Below s.w (2^s.len) (s.unitsAt e) :=
  ((_root_.Uniform2754.SideEval.Wide.guardIff (by have := G.w17; omega) G.len).mp g.2.1).2

theorem unitsVec (e : ℕ) : s.unitsAt e = Wide.vec s.w s.S (fun b => Wide.digit s.w b (s.unitsAt e)) := by
  rw [_root_.Uniform2754.SideEval.Wide.vecDigit]
  unfold Fwd.Sweep.unitsAt
  dsimp only
  rw [Nat.mod_mod_of_dvd _ (dvd_refl _)]

theorem xVec {e : ℕ} (g : Sw.Guards s e) :
    Sw.X s e = Wide.vec s.w (Sw.n s e*s.S) (fun i => Wide.digit s.w i (Sw.X s e)) := by
  rw [_root_.Uniform2754.SideEval.Wide.vecDigit,Nat.mod_eq_of_lt (guardX G g).1]

theorem costEq {e : ℕ} (g : Sw.Guards s e) :
    Sw.cost s e = if s.m ≤ (Fwd.decodeS e).1 then
      Wide.vec s.w (Sw.n s e*s.S) (fun i => Fwd.feeDigit (s.coef e) s.shift
        (Wide.digit s.w (i % s.S) (s.unitsAt e)) (Wide.digit s.w i (Sw.X s e))) else 0 := by
  unfold Sw.cost
  conv_lhs => rw [xVec G g]
  exact Fwd.costRowVec s (by have := G.w17; omega) G.S0 G.rnd (fun i _ => (guardX G g).2 i)
    (unitsVec G e) (fun b _ => guardU G g b) G.len g.2.2

theorem costDigitLt {e : ℕ} (g : Sw.Guards s e) (i : ℕ) : Wide.digit s.w i (Sw.cost s e) < 2^(s.work+10) := by
  rw [costEq G g]
  split
  · by_cases hi : i < Sw.n s e*s.S
    · rw [_root_.Uniform2754.SideEval.Wide.digitVec _ hi]
      · exact Fwd.feeDigitLt s g.2.2 ((guardX G g).2 i) (guardU G g _)
      · intro j _
        exact (Fwd.feeDigitLt s g.2.2 ((guardX G g).2 j) (guardU G g _)).trans_le
          (Nat.pow_le_pow_right (by decide) (by have := G.room; omega))
    · rw [_root_.Uniform2754.SideEval.Wide.digitHigh (n := Sw.n s e*s.S) ?_ (by omega)]
      · positivity
      · exact _root_.Uniform2754.SideEval.Wide.vecBound fun j _ =>
          (Fwd.feeDigitLt s g.2.2 ((guardX G g).2 j) (guardU G g _)).trans_le
            (Nat.pow_le_pow_right (by decide) (by have := G.room; omega))
  · simp [Wide.digit]

theorem costLt {e : ℕ} (g : Sw.Guards s e) : Sw.cost s e < 2^(Sw.n s e*s.S*s.w) := by
  rw [costEq G g]
  split
  · exact _root_.Uniform2754.SideEval.Wide.vecBound fun j _ =>
      (Fwd.feeDigitLt s g.2.2 ((guardX G g).2 j) (guardU G g _)).trans_le
        (Nat.pow_le_pow_right (by decide) (by have := G.room; omega))
  · positivity

theorem nLe (e : ℕ) (he : e ≤ s.top) : Sw.n s e ≤ 2048 := by
  have := G.top; unfold Sw.n; omega

theorem costVec {e : ℕ} (g : Sw.Guards s e) :
    Sw.cost s e = Wide.vec s.w (Sw.n s e*s.S) (fun i => Wide.digit s.w i (Sw.cost s e)) := by
  rw [_root_.Uniform2754.SideEval.Wide.vecDigit,Nat.mod_eq_of_lt (costLt G g)]

theorem FEq {b e k : ℕ} (hb : b < s.S) (hk : k < Sw.n s e) :
    Sw.F s b e (Sw.lo s e + k) = Wide.digit s.w (k*s.S + b) (Sw.cost s e) := by
  unfold Sw.F
  rw [if_pos (by unfold Sw.n at hk; omega),Nat.add_sub_cancel_left]

/-- Entry `k` of the prefix row of tile `e` is the partial sums of the table. -/
theorem entryC {e k : ℕ} (he : e ≤ s.top) (g : Sw.Guards s e) (hk : k < Sw.n s e) :
    s.entry k (Sw.C s e) = Wide.vec s.w s.S (fun b => ∑ k' ∈ range (k+1), Wide.digit s.w (k'*s.S + b) (Sw.cost s e)) := by
  have hS := G.S0
  have pv := Fwd.prefixVec (w := s.w) (S := s.S) (n := Sw.n s e) (by have := G.w17; omega) hS
    (k := s.work+10) (by have := G.room; omega) (nLe G e he) (fun i => Wide.digit s.w i (Sw.cost s e))
    (fun i _ => costDigitLt G g i)
  have hC : Sw.C s e = Wide.vec s.w (Sw.n s e*s.S)
      (fun i => ∑ k' ∈ range (i/s.S+1), Wide.digit s.w (k'*s.S + i%s.S) (Sw.cost s e)) := by
    unfold Sw.C Fwd.Sweep.prefixSums
    conv_lhs => rw [costVec G g]
    exact pv
  rw [Fwd.entryVec,hC]
  refine _root_.Uniform2754.SideEval.Wide.same fun b hb => ?_
  have hi : k*s.S + b < Sw.n s e*s.S := by
    have : (k+1)*s.S ≤ Sw.n s e*s.S := Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at this; omega
  rw [_root_.Uniform2754.SideEval.Wide.digitVec _ hi]
  · rw [show (k*s.S+b)/s.S = k by
        rw [Nat.add_comm,Nat.add_mul_div_right _ _ hS,Nat.div_eq_of_lt hb,zero_add],
      Nat.mul_add_mod_of_lt hb]
  · intro i hi'
    exact (Fwd.prefixSmall hS (by have := G.room; omega) (nLe G e he) _
      (fun i _ => costDigitLt G g i) i hi').trans_lt
      (Nat.pow_lt_pow_right (by decide) (by have := G.room; omega))

theorem CZero {e : ℕ} (h0 : Sw.n s e = 0) : Sw.C s e = 0 := by
  unfold Sw.C Fwd.Sweep.prefixSums
  rw [h0]; simp [Nat.mod_one]

end

/-- Values of a table row below a cut, as a sum over the positions `lo ..`. -/
theorem cutSum (G' : ℕ → ℕ) (r c l : ℕ) :
    (∑ r' ∈ range r, if r' < c then (if l ≤ r' ∧ r' < r then G' r' else 0) else 0) =
      ∑ k' ∈ range (min r c - l), G' (l + k') := by
  have e1 : ∀ r' ∈ range r, (if r' < c then (if l ≤ r' ∧ r' < r then G' r' else 0) else 0) =
      if r' ∈ Ico l (min r c) then G' r' else 0 := by
    intro r' hr'
    have := mem_range.mp hr'
    by_cases h1 : r' < c <;> by_cases h2 : l ≤ r' <;> simp [h1,h2,mem_Ico] <;> omega
  rw [sum_congr rfl e1,sum_ite_mem,inter_eq_right.mpr (fun x hx => by
    simp only [mem_Ico] at hx; exact mem_range.mpr (by omega)),sum_Ico_eq_sum_range]

theorem sumLe (G' : ℕ → ℕ) (K B : ℕ) (hK : K ≤ 2048) (hG : ∀ k < K, G' k < 2^B) :
    ∑ k ∈ range K, G' k ≤ 2^(B+11) := by
  calc ∑ k ∈ range K, G' k ≤ ∑ k ∈ range K, 2^B := sum_le_sum fun k hk => (hG k (mem_range.mp hk)).le
    _ = K*2^B := by simp
    _ ≤ 2^11*2^B := Nat.mul_le_mul_right _ (le_trans hK (by norm_num))
    _ = 2^(B+11) := by rw [pow_add,mul_comm]

section
variable {s : Fwd.Sweep} (G : Sw.Good s)
include G

omit G in
theorem hbeq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff,Nat.beq_eq,decide_eq_true_iff]

omit G in
theorem hble (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff,Nat.ble_eq,decide_eq_true_iff]

omit G in
theorem entryZero (s : Fwd.Sweep) (k : ℕ) : s.entry k 0 = 0 := by
  simp [Fwd.Sweep.entry]

omit G in
theorem sumF (s : Fwd.Sweep) (b r c : ℕ) :
    (∑ r' ∈ range r, if r' < c then Sw.F s b r r' else 0) =
      ∑ k' ∈ range (min r c - Sw.lo s r), Wide.digit s.w (k'*s.S+b) (Sw.cost s r) := by
  unfold Sw.F
  rw [cutSum (fun r' => Wide.digit s.w ((r' - Sw.lo s r)*s.S + b) (Sw.cost s r))]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.add_sub_cancel_left]

omit G in
theorem vecZero (w n : ℕ) : vec w n (fun _ => 0) = 0 := by simp [Fwd.vecEnc]

/-- A row read at a cut. -/
theorem readVec {r : ℕ} (hr : r ≤ s.top) (g : Sw.Guards s r) (c : ℕ) :
    s.readRow c (Sw.row s r) = Wide.vec s.w s.S (fun b => (if r = 0 then s.scale else 0) +
      ∑ r' ∈ range r, if r' < c then Sw.F s b r r' else 0) := by
  have hw : 0 < s.w := by have := G.w17; omega
  simp only [sumF]
  rw [← _root_.Uniform2754.SideEval.Wide.plus (f := fun _ => if r = 0 then s.scale else 0)]
  unfold Fwd.Sweep.readRow Sw.row
  dsimp only
  congr 1
  · rw [hbeq]
    by_cases h0 : r = 0
    · simp only [h0,decide_true,cond_true,if_true]
      exact _root_.Uniform2754.SideEval.Wide.seedEq hw
    · simp only [h0,decide_false,cond_false,if_false]
      exact (vecZero _ _).symm
  · rw [hble,hble]
    by_cases hA : c ≤ Sw.lo s r
    · simp only [hA,decide_true,cond_true]
      rw [show min r c - Sw.lo s r = 0 by omega]
      simp [vecZero]
    · simp only [hA,decide_false,cond_false]
      by_cases hB : r ≤ c
      · simp only [hB,decide_true,cond_true]
        rw [show min r c = r by omega]
        by_cases h0 : Sw.n s r = 0
        · rw [CZero G h0,entryZero,show r - Sw.lo s r = 0 from h0]
          simp [vecZero]
        · rw [entryC G hr g (by omega),show Sw.n s r - 1 + 1 = r - Sw.lo s r by unfold Sw.n at h0 ⊢; omega]
      · simp only [hB,decide_false,cond_false]
        rw [entryC G hr g (by unfold Sw.n; omega),show min r c - Sw.lo s r = c - Sw.lo s r - 1 + 1 by omega]

theorem readLt {r : ℕ} (hr : r ≤ s.top) (g : Sw.Guards s r) (b c : ℕ) :
    (if r = 0 then s.scale else 0) + (∑ r' ∈ range r, if r' < c then Sw.F s b r r' else 0) <
      2^s.w := by
  rw [sumF]
  have t := G.top
  have h1 := sumLe _ (min r c - Sw.lo s r) (s.work+10) (by omega) (fun k _ => costDigitLt G g (k*s.S+b))
  have h2 : (if r = 0 then s.scale else 0) ≤ 2^s.work := by
    split
    · exact Nat.pow_le_pow_right (by decide) G.bits
    · exact Nat.zero_le _
  have h3 : 2^s.work + 2^(s.work+10+11) < 2^s.w := by
    have := G.room
    calc 2^s.work + 2^(s.work+10+11) < 2^(s.work+21) + 2^(s.work+21) := by
          have : 2^s.work < 2^(s.work+21) := Nat.pow_lt_pow_right (by decide) (by omega)
          rw [show s.work+10+11 = s.work+21 by omega]; omega
      _ = 2^(s.work+22) := by rw [pow_succ]; ring
      _ ≤ 2^s.w := Nat.pow_le_pow_right (by decide) G.room
  omega

theorem readFwd {r e : ℕ} (hr : r ≤ s.top) (g : Sw.Guards s r) :
    s.readRow (Sw.lo s e) (Sw.row s r) = Wide.vec s.w s.S (fun b => fwdIn (Sw.F s b) s.g s.scale r e) := by
  rw [readVec G hr g]
  refine _root_.Uniform2754.SideEval.Wide.same fun b _ => ?_
  unfold fwdIn
  congr 1
  refine sum_congr rfl fun r' _ => ?_
  by_cases h : r' < Sw.lo s e
  · rw [if_pos h,if_pos (by unfold Sw.lo at h; omega)]
  · rw [if_neg h,if_neg (by unfold Sw.lo at h; omega)]

theorem fwdInLt {r e : ℕ} (hr : r ≤ s.top) (g : Sw.Guards s r) (b : ℕ) :
    fwdIn (Sw.F s b) s.g s.scale r e < 2^s.w := by
  have := readLt G hr g b (Sw.lo s e)
  unfold fwdIn
  convert this using 2
  refine sum_congr rfl fun r' _ => ?_
  by_cases h : r' < Sw.lo s e
  · rw [if_pos h,if_pos (by unfold Sw.lo at h; omega)]
  · rw [if_neg h,if_neg (by unfold Sw.lo at h; omega)]

end

theorem gatherEq (s : Fwd.Sweep) (l : ℕ) :
    ∀ k m X0, k ≤ m → s.gather l k ((List.range m).reverse.map (Sw.row s)) X0 =
      X0 + ∑ j ∈ range k, s.readRow l (Sw.row s (m-1-j)) <<< ((m-1-j-l)*s.VW) := by
  intro k
  induction k with
  | zero => intro m X0 _; simp [Fwd.Sweep.gather]
  | succ k ih =>
    intro m X0 hk
    obtain ⟨m',rfl⟩ : ∃ m', m = m'+1 := ⟨m-1,by omega⟩
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.map_cons]
    change s.gather l k ((List.range m').reverse.map (Sw.row s))
      (X0 + (s.readRow l (Sw.row s m') <<< ((m'-l)*s.VW))) = _
    rw [ih m' _ (by omega),sum_range_succ',add_assoc]
    congr 1
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [show m'+1-1-(j+1) = m'-1-j by omega]

section
variable {s : Fwd.Sweep} (G : Sw.Good s)
include G

/-- The packed input of tile `e`. -/
theorem XVec {e : ℕ} (he : e ≤ s.top) (g : ∀ r < e, Sw.Guards s r) :
    Sw.X s e = Wide.vec s.w (Sw.n s e*s.S)
      (fun i => fwdIn (Sw.F s (i%s.S)) s.g s.scale (Sw.lo s e + i/s.S) e) := by
  have hS := G.S0
  unfold Sw.X
  rw [runRows,gatherEq s _ _ _ _ (by unfold Sw.n; omega),zero_add,Fwd.vecSplit]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  have hr : e - 1 - (Sw.n s e - 1 - k) = Sw.lo s e + k := by unfold Sw.n at hk' ⊢; omega
  rw [hr,show Sw.lo s e + k - Sw.lo s e = k by omega,readFwd G (by omega) (g _ (by unfold Sw.n at hk'; omega)),
    Nat.shiftLeft_eq,show k*s.VW = k*s.S*s.w by unfold Fwd.Sweep.VW; ring]
  congr 1
  refine _root_.Uniform2754.SideEval.Wide.same fun b hb => ?_
  rw [show (k*s.S+b)/s.S = k by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ hS,Nat.div_eq_of_lt hb,zero_add],
    Nat.mul_add_mod_of_lt hb]

theorem XDigit {e : ℕ} (he : e ≤ s.top) (g : ∀ r < e, Sw.Guards s r) {i : ℕ} (hi : i < Sw.n s e*s.S) :
    Wide.digit s.w i (Sw.X s e) = fwdIn (Sw.F s (i%s.S)) s.g s.scale (Sw.lo s e + i/s.S) e := by
  rw [XVec G he g]
  refine _root_.Uniform2754.SideEval.Wide.digitVec (fun j hj => ?_) hi
  have h1 : j/s.S < Sw.n s e := by rw [Nat.div_lt_iff_lt_mul G.S0]; exact hj
  have h2 : Sw.lo s e + j/s.S < e := by
    have h3 : Sw.n s e = e - Sw.lo s e := rfl
    generalize j/s.S = q at h1 ⊢
    omega
  have h4 : Sw.lo s e + j/s.S ≤ s.top := by
    generalize j/s.S = q at h2 ⊢
    omega
  exact fwdInLt G h4 (g _ h2) _

theorem swCostDigit {e : ℕ} (g : Sw.Guards s e) {i : ℕ} (hi : i < Sw.n s e*s.S) :
    Wide.digit s.w i (Sw.cost s e) = if s.m ≤ (Fwd.decodeS e).1 then Fwd.feeDigit (s.coef e) s.shift
      (Wide.digit s.w (i % s.S) (s.unitsAt e)) (Wide.digit s.w i (Sw.X s e)) else 0 := by
  rw [costEq G g]
  split
  · refine _root_.Uniform2754.SideEval.Wide.digitVec (fun j _ => ?_) hi
    exact (Fwd.feeDigitLt s g.2.2 ((guardX G g).2 j) (guardU G g _)).trans_le
      (Nat.pow_le_pow_right (by decide) (by have := G.room; omega))
  · simp [Wide.digit]

/-- A passing sweep gives the forward table of block `b`. -/
theorem sweepFwdOK (ok : (s.run (s.top+1)).ok = true) (stat : s.staticOK = true)
    {b : ℕ} (hb : b < s.S) :
    FwdOK (areaFee s.m s.L s.h s.p s.Q s.I s.E (s.Y0 + b*s.D)) (Sw.F s b) s.g s.top s.scale := by
  have gs := runOk s _ ok
  have t := G.top
  intro e r hre hey hst
  have hS := G.S0
  have hlo : Sw.lo s e ≤ r := by unfold Sw.lo; omega
  have hk : r - Sw.lo s e < Sw.n s e := by unfold Sw.n; omega
  have hi : (r - Sw.lo s e)*s.S + b < Sw.n s e*s.S := by
    have : (r - Sw.lo s e + 1)*s.S ≤ Sw.n s e*s.S := Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at this; omega
  have hq : ((r - Sw.lo s e)*s.S + b)/s.S = r - Sw.lo s e := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hS,Nat.div_eq_of_lt hb,zero_add]
  have hm : ((r - Sw.lo s e)*s.S + b) % s.S = b := Nat.mul_add_mod_of_lt hb
  have ge : Sw.Guards s e := gs e (by omega)
  have FE := FEq G hb hk
  rw [Nat.add_sub_cancel' hlo] at FE
  rw [FE,swCostDigit G ge hi,XDigit G hey (fun r' hr' => gs r' (by omega)) hi,hq,hm,
    Nat.add_sub_cancel' hlo,
    unitsAtDigit s G.w17 G.D0 G.D16 G.nr G.L0 G.lay stat (by omega) (by omega) hb]
  have dec := decodeSEq (b := e) (by omega)
  unfold areaFee
  dsimp only
  rw [dec]
  split
  · unfold Fwd.Sweep.coef Fwd.feeDigit
    dsimp only
    rw [dec,baseSEq]
    have := feeRound (a1 := (_root_.Uniform2754.SideEval.base (_root_.Uniform2754.SideEval.decode e).1
        (_root_.Uniform2754.SideEval.decode e).2 s.p).1) (s := s.shift)
      (U := areaUnits s.L s.h (((s.Y0 + b*s.D : ℕ)):ℤ)
        ((_root_.Uniform2754.SideEval.decode e).1,((_root_.Uniform2754.SideEval.decode e).2:ℤ))
        s.I s.E)
      (_root_.Uniform2754.SideEval.Wide.basicPos (_root_.Uniform2754.SideEval.decode e).1
        (_root_.Uniform2754.SideEval.decode e).2 s.p) G.Q0 (le_refl (fwdIn (Sw.F s b) s.g s.scale r e))
    refine this.trans (le_of_eq ?_)
    unfold _root_.Uniform2754.SideEval.Wide.upward Fwd.upw
    rw [mul_comm (fwdIn (Sw.F s b) s.g s.scale r e)]
  · exact Nat.zero_le _

/-- The outputs of a passing sweep are the values at the stops of the blocks. -/
theorem outEq (stat : s.staticOK = true) (ok : (s.run (s.top+1)).ok = true) {e : ℕ}
    (hey : e ≤ s.top) (h1 : s.Y0 ≤ e) (h2 : e < s.Y0 + s.S*s.D) :
    Sw.outV s e = fwdOut (Sw.F s ((e-s.Y0)/s.D)) s.scale e := by
  have gs := runOk s _ ok
  have ge : Sw.Guards s e := gs e (by omega)
  have hS := G.S0
  set bb := (e-s.Y0)/s.D
  have hbb : bb < s.S := by
    rw [Nat.div_lt_iff_lt_mul G.D0]; omega
  unfold Sw.outV fwdOut
  rw [hbeq]
  congr 1
  · by_cases h0 : e = 0 <;> simp [h0]
  have s1 : (∑ r ∈ range e, Sw.F s bb e r) = ∑ r ∈ range e, if r < e then Sw.F s bb e r else 0 :=
    sum_congr rfl fun r hr => by rw [if_pos (mem_range.mp hr)]
  rw [s1,sumF,min_self,show e - Sw.lo s e = Sw.n s e from rfl,Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]
  change Wide.digit s.w bb _ = _
  by_cases h0 : Sw.n s e = 0
  · rw [CZero G h0,entryZero,h0]
    simp [Wide.digit]
  · rw [entryC G hey ge (by omega),show Sw.n s e - 1 + 1 = Sw.n s e by omega]
    refine _root_.Uniform2754.SideEval.Wide.digitVec (fun b' _ => ?_) hbb
    have := sumLe _ (Sw.n s e) (s.work+10) (nLe G e hey) (fun k _ => costDigitLt G ge (k*s.S+b'))
    exact this.trans_lt (Nat.pow_lt_pow_right (by decide) (by have := G.room; omega))

end

/-- What a passing check says. -/
theorem checkSpec {s : Fwd.Sweep} {outs : List ℕ} (h : s.check outs = true) :
    s.staticOK = true ∧ (s.run (s.top+1)).ok = true ∧
      outs = ((List.range (s.top+1)).reverse.filter
        (fun e => Nat.ble s.Y0 e && Nat.blt e (s.Y0+s.S*s.D))).map (Sw.outV s) := by
  have h' : (s.staticOK && (s.run (s.top+1)).ok && ((s.run (s.top+1)).out == outs)) = true := h
  simp only [Bool.and_eq_true,beq_iff_eq] at h'
  obtain ⟨⟨a,b⟩,c⟩ := h'
  exact ⟨a,b,by rw [← c,runOut]⟩

#print axioms sweepFwdOK
#print axioms outEq
#print axioms checkSpec

end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
