import Uniform2754ChainWarmProofTraceBulkProposal
import Uniform2754ChainWarmProofTraceBulkWindow
import Uniform2754ChainWarmProofTraceBulkMat
namespace WarmCore.Intake.Light.Bulk

open Lean Elab Term

abbrev CachedMat := Nat → Nat → Nat → Mat
def readMats (xs : List (List Mat)) : CachedMat := fun l g G =>
  (xs.getD l []).getD (2*g+G) .stop

def literalMat : Mat → Expr
  | .stop => mkConst ``Mat.stop
  | .cell j c tail => mkApp3 (mkConst ``Mat.cell) (mkRawNatLit j) (mkRawNatLit c) (literalMat tail)

/-- Propose the middle cube's repeated matrix rows. The book checks
each offset and coefficient via checkedMats before any use. -/
elab "warmPayRows%" : term => do
  let v := Cube16B7.data
  let ty := Lean.mkConst ``Mat
  let rows ← (List.range 10).mapM fun l => do
    Meta.mkListLit ty ((List.range 20).map fun i =>
      literalMat (make (pairs v l) l (i/2) (i%2)))
  let data ← Meta.mkListLit (mkApp (mkConst ``List [.zero]) ty) rows
  return mkApp (Lean.mkConst ``readMats) data

def matSame : Mat → Mat → Bool
  | .stop,.stop => true
  | .cell j c t,.cell k d u => j == k && c == d && matSame t u
  | _,_ => false

theorem matSame_eq (m k : Mat) (h : matSame m k = true) : m = k := by
  induction m generalizing k with
  | stop => cases k <;> simp [matSame] at h ⊢
  | cell j c t ih =>
    cases k with
    | stop => simp [matSame] at h
    | cell l d r =>
      simp only [matSame,Bool.and_eq_true,beq_iff_eq] at h
      rw [h.1.1,h.1.2,ih r h.2]

def checkedMats (A : Cube) (T : CachedMat) :=
  (List.range 10).all fun l => (List.range 10).all fun g =>
    (List.range (min g 1+1)).all fun G => matSame (T l g G) (matrix (pairs A) l g G)

/-- The root uses a width-specific cube. Above g = 9 the first middle
stage can still need rows outside the shared table. -/
def cachedMat (s : Setup) (T : CachedMat) (n l g G : Nat) :=
  atIndex l fun l => atIndex g fun g => atIndex G fun G =>
    if 0 < n ∧ g ≤ 9 then T l g G else matrix (pairs (s.stage n)) l g G

theorem cached_eq (s : Setup) (T : CachedMat) (n l g G : Nat)
    (hl : l ≤ 9) (hg : G ≤ min g 1) (ok : checkedMats s.middle T = true) :
    cachedMat s T n l g G = matrix (pairs (s.stage n)) l g G := by
  simp only [cachedMat,atIndex_eq]
  split
  next h =>
    simp only [checkedMats,List.all_eq_true,List.mem_range] at ok
    rw [Setup.stage,if_neg (by omega)]
    exact matSame_eq _ _ (ok l (by omega) g (by omega) G (by omega))
  rfl
end WarmCore.Intake.Light.Bulk

namespace WarmCore.Intake.Light.Stream
open Token
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 65536

/-- Each dot product reads only samples from the verified part of the cache. -/
theorem valid_dot (s : Setup) (n : Nat) (w : Occupancy) (r : Bank) (a b : Nat)
    (h : Ready s n w r) (hw : w = s.state n) (l i g F G : Nat) (hg : G ≤ g) (hq : l+i+g ≤ s.q)
    (A : Sheet) :
    dot l (entries (together s n w r a b) l i g F G) A =
    dot l (entries (Sparse.sample w s.q a b) l i g F G) A := by
  rw [←shortSample_eq s n _ _ w hw]
  unfold dot
  apply Bulk.acc_congr; intro j hj
  apply Bulk.acc_congr; intro t ht
  apply congrArg (fun x => x * A j t)
  unfold entries
  apply Bulk.acc_congr; intro H hH
  unfold feed
  split
  · rfl
  rw [together_eq _ _ _ _ _ _ h _ _ _ _ _ _ (by omega) (by omega)]

theorem valid_sparse (s : Setup) (n : Nat) (w : Occupancy) (r : Bank) (a b : Nat)
    (hw : w = s.state n) : Bulk.SparseAt n (together s n w r a b) := by
  intro k i g F G m h
  unfold together
  split
  next he =>
    subst n
    have z := ageZero (support s 0 i g (by simp [gone]; omega)) s.q a b large k 0 F G
    simp only [Nat.add_zero] at z
    simp only [shortSample,hw,shortFold_eq s 0,Flow.memo_eq,z,Bits.part,
      Nat.zero_shiftRight,Nat.zero_mod,Nat.zero_add,divzero]
  next he =>
    have hz : (0 < n ∧ 9 < k+i) ∨ (1 < n ∧ 9 < g) := by omega
    simp only [windowSample,window,Flow.atNat_eq,if_pos hz,extract,Bulk.digitAt,Bits.part,
      Nat.zero_shiftRight,Nat.zero_mod]
    change (0+(a^(s.q-(k+i+g))-1))/a^(s.q-(k+i+g)) = 0
    rw [Nat.zero_add,divzero]

def cheap (n : Nat) (V : Samples) (r i F : Nat) :=
  Bulk.atIndex r fun r => Bulk.atIndex i fun i => Bulk.atIndex F fun F =>
    Bulk.small n V r i F

def checkBound (A : Cube) (l g G : Nat) :=
  Bulk.atIndex l fun l => Bulk.atIndex g fun g => Bulk.atIndex G fun G =>
    Bulk.safe A l g G

/-- The coefficient bound is uniform over the allowed loads and all stages
that use this cube. Each shared book checks the table once. -/
def matrixBounds (A : Cube) :=
  (List.range 10).all fun l => (List.range (29-l)).all fun g =>
    (List.range (min g 1+1)).all fun G => checkBound (bounds A) l g G

def quick (s : Setup) (T : Bulk.CachedMat) (n : Nat) (w : Occupancy) (cached old : Bank) (l i g F G : Nat) :=
  if gone n i g || decide (9<l ∨ g<G) then cell s n w cached l i g F G else
  let a := (Setup.age s.u n).1
  let b := (Setup.age s.u n).2
  let V := together s n w old a b
  (decide (0 < n ∧ s.q ≤ 28 ∧ a ≤ 2048 ∧ b ≤ 2048) ||
    decide (Sparse.fold w s.q a b 1 l i g F G < large)) &&
    cheap n V (l+g) i F &&
      (Packet.fee l (Bulk.evalBatch (Bulk.diagonal n V (l+g) i F)
        (Bulk.batch (Bulk.cachedMat s T n l g G))) == cached l i g F G)

theorem quick_ok {s : Setup} {T : Bulk.CachedMat}
    (mat : Bulk.checkedMats s.middle T = true) {n : Nat} {w : Occupancy} {cached old : Bank} {l i g F G : Nat}
    (hw : w = s.state n) (ho : Ready s n w old) (hq : l+i+g ≤ s.q) (hG : G ≤ 1)
    (upper : s.q ≤ 28) (limit : matrixBounds (s.stage n) = true)
    (h : quick s T n w cached old l i g F G = true) : cell s n w cached l i g F G = true := by
  unfold quick at h
  split at h
  · exact h
  next e =>
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at e
    simp only [Bool.and_eq_true,cheap,Bulk.atIndex_eq] at h
    have hl : l ≤ 9 := by omega
    have hv := valid_sparse s n w old (Setup.age s.u n).1 (Setup.age s.u n).2 hw
    simp only [matrixBounds,List.all_eq_true,List.mem_range,checkBound,Bulk.atIndex_eq] at limit
    have bound := Bulk.enough n _ _ l i g F G hl hv h.1.2
      (limit l (by omega) g (by omega) G (by omega))
    have hg : G ≤ g := by omega
    rw [Bulk.cached_eq s T n l g G hl (by omega) mat] at h
    rw [←Bulk.quote] at h
    rw [Bulk.quote_eq n _ _ l i g F G hl hv h.1.2,valid_dot s n w old _ _ ho hw l i g F G hg hq] at h
    rw [valid_dot s n w old _ _ ho hw l i g F G hg hq] at bound
    simp only [cell,if_neg e.1,h.1.1,Bool.true_and,Sparse.dot_eq,
      decide_eq_true bound,h.2,Bool.or_true]

/-- Check all rows with the same l+g together so the kernel shares the packed word. -/
def quickPart (s : Setup) (T : Bulk.CachedMat) (n : Nat) (w : Occupancy) (cached old : Bank) (r : Nat) :=
  (List.range (s.q-r+1)).all fun i =>
    (List.range (min i 1+1)).all fun F =>
      (List.range (r+1)).all fun l =>
        (List.range (min (r-l) 1+1)).all fun G => quick s T n w cached old l i (r-l) F G

theorem quick_advance {s : Setup} {T : Bulk.CachedMat}
    (mat : Bulk.checkedMats s.middle T = true) {n : Nat} {w : Occupancy} {debt : Nat → Nat} {cached old : Bank}
    (h : Saved s n w debt) (hq : 9 ≤ s.q ∧ s.q ≤ 28) (limit : matrixBounds (s.stage n) = true)
    (ho : Ready s n w old)
    (ok : (List.range (s.q+1)).all (quickPart s T n w cached old) = true) :
    let r := patch s.q (s.rank n w) cached
    Saved s (n+1) (clip s.late r) (nextLoss s n w r debt) := by
  apply advance h hq.1
  simp only [part,slot,quickPart,List.all_eq_true,List.mem_range] at ok ⊢
  intro l hl i hi g hg F hF G hG
  have z := ok (l+g) (by omega) i (by omega) F hF l (by omega) G (by omega)
  rw [Nat.add_sub_cancel_left] at z
  exact quick_ok mat h.seen ho (by omega) (by omega) hq.2 limit z

#print axioms quick_advance
end WarmCore.Intake.Light.Stream

namespace WarmCore.Intake.Light.Bulk
open Token
open _root_.WarmCore.Intake.Light.Stream
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 65536

/-- Initially only g = 0 is live. The i bound applies after the first
transition and the g bound after the second. -/
def stopI (n d : Nat) := if n = 0 then d else min d 9
def stopG (n d : Nat) := if n = 0 then 0 else if n = 1 then d else min d 9

def scanGood (n q late : Nat) (r : Bank) :=
  decide (q ≤ 28 ∧ late ≤ high) &&
    (List.range (min q 9+1)).all fun l =>
    (List.range (stopI n (q-l)+1)).all fun i =>
    (List.range (stopG n (q-l-i)+1)).all fun g =>
    (List.range (min i 1+1)).all fun F =>
    (List.range (min g 1+1)).all fun G => bounded l (r l i g F G)

def scanWords (n q : Nat) (r : Bank) (a : Nat → Nat → Nat) (l : Nat) :=
  Flow.atNat l fun l =>
    accumulate (fun i => accumulate (fun g => accumulate (fun F =>
      accumulate (fun G => a l (r l i g F G)) (min g 1+1))
      (min i 1+1)) (stopG n (q-l-i)+1)) (stopI n (q-l)+1)

def scanKeep (n q late : Nat) (r : Bank) (k : Nat) :=
  accumulate (fun i =>
    if k+i ≤ 9 then
      let x := scanWords n q r (fun l => keep l late) (k+i)
      digitAt x k + if i=0 then 0 else digitAt x (k+i+1+k)
    else 0) (q-k+1)

def scanFull (n q : Nat) (r : Bank) (k : Nat) :=
  accumulate (fun i =>
    if k+i ≤ 9 then
      let x := scanWords n q r (fun _ x => x) (k+i)
      digitAt x k + digitAt x (k+i+1+k)
    else 0) (q-k+1)

def scanGross (n q late : Nat) (r : Bank) (fine closed : List Nat) :=
  scanGood n q late r &&
    decide ((List.range (q+1)).map (scanKeep n q late r) = fine) &&
    decide ((List.range (q+1)).map (fun k => scanFull n q r k - scanKeep n q late r k) = closed)

def Zeros (n q : Nat) (r : Bank) :=
  ∀ l i g F G, l ≤ 9 → l+i+g ≤ q → F ≤ min i 1 → G ≤ min g 1 →
    gone n i g = true → r l i g F G = 0

/-- Inactive entries were already checked against zero by the rank proof. -/
theorem zeros {s : Setup} {T : CachedMat} {n : Nat} {w : Occupancy} {r old : Bank}
    (ok : (List.range (s.q+1)).all (quickPart s T n w r old) = true) :
    Zeros n s.q r := by
  intro l i g F G hl hq hF hG h
  simp only [quickPart,List.all_eq_true,List.mem_range] at ok
  have t := ok (l+g) (by omega) i (by omega) F (by omega) l (by omega) G (by omega)
  rw [Nat.add_sub_cancel_left] at t
  simpa [quick,h,cell,show ¬9<l by omega] using t

theorem offI (n d i g : Nat) (hi : stopI n d < i) (hd : i ≤ d) : gone n i g = true := by
  unfold stopI at hi
  unfold gone
  split at hi <;> split <;> simp <;> omega

theorem offG (n d i g : Nat) (hg : stopG n d < g) (hd : g ≤ d) : gone n i g = true := by
  unfold stopG at hg
  unfold gone
  split
  next e => simp [e] at hg ⊢; omega
  next e =>
    rw [if_neg e] at hg
    simp
    split at hg <;> omega

theorem scan_good {n q late : Nat} {r : Bank} (z : Zeros n q r)
    (ok : scanGood n q late r = true) : good q late r = true := by
  simp only [scanGood,good,validLayer,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok ⊢
  refine ⟨ok.1,?_⟩
  intro l hl i hi g hg F hF G hG
  by_cases h : i ≤ stopI n (q-l) ∧ g ≤ stopG n (q-l-i)
  · exact ok.2 l hl i (by omega) g (by omega) F hF G hG
  have bad : gone n i g = true := by
    by_cases a : i ≤ stopI n (q-l)
    · exact offG n (q-l-i) i g (by omega) (by omega)
    exact offI n (q-l) i g (by omega) (by omega)
  rw [z l i g F G (by omega) (by omega) (by omega) (by omega) bad]
  simp [bounded]

theorem acc_empty (f : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = 0) :
    accumulate f n = 0 := by
  exact (acc_congr f (fun _ => 0) n h).trans (accZero _ n (fun _ => rfl))

theorem scan_words (n q : Nat) (r : Bank) (a : Nat → Nat → Nat) (l : Nat)
    (hl : l ≤ 9) (hq : l ≤ q) (z : Zeros n q r) (zero : a l 0 = 0) :
    scanWords n q r a l = words q r a l := by
  simp only [scanWords,words,Flow.atNat_eq,layer]
  have left : stopI n (q-l) ≤ q-l := by unfold stopI; split <;> omega
  have right (d : Nat) : stopG n d ≤ d := by
    unfold stopG
    split
    · omega
    split <;> omega
  symm
  refine Eq.trans (acc_cut _ _ (stopI n (q-l)+1) (by omega) ?_).symm ?_
  · intro i hi hi'
    have h := offI n (q-l) i
    apply acc_empty; intro g hg
    have bad := h g (by omega) (by omega)
    apply acc_empty; intro F hF
    apply acc_empty; intro G hG
    rw [z l i g F G hl (by omega) (by omega) (by omega) bad,zero]
  apply acc_congr; intro i hi
  symm
  apply acc_cut
  · exact Nat.succ_le_succ (right _)
  intro g hg hg'
  have bad := offG n (q-l-i) i g (by omega) (by omega)
  apply acc_empty; intro F hF
  apply acc_empty; intro G hG
  rw [z l i g F G hl (by omega) (by omega) (by omega) bad,zero]

/-- Reuse the checked zero region for the fee bound and both totals. -/
theorem scan_ok {n q late : Nat} {r : Bank} {fine closed : List Nat}
    (z : Zeros n q r) (ok : scanGross n q late r fine closed = true) :
    compareGross q late r fine closed = true := by
  have t (k : Nat) (hk : k ∈ List.range (q+1)) :
      kept q late r k = scanKeep n q late r k ∧ full q r k = scanFull n q r k := by
    rw [List.mem_range] at hk
    constructor
    · unfold kept scanKeep
      apply acc_congr; intro i hi
      by_cases h : k+i ≤ 9
      · rw [if_pos h,scan_words n q r _ _ h (by omega) z (by simp [keep])]
        cases i <;> simp [keptArm,h,position] <;> omega
      simp [keptArm,h]
    unfold full scanFull
    apply acc_congr; intro i hi
    by_cases h : k+i ≤ 9
    · rw [if_pos h,scan_words n q r _ _ h (by omega) z rfl]
      simp [fullArm,h,position]
    simp [fullArm,h]
  simp only [scanGross,compareGross,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  refine ⟨⟨scan_good z ok.1.1,?_⟩,?_⟩
  · rw [←ok.1.2]
    exact List.map_congr_left (fun k hk => (t k hk).1)
  rw [←ok.2]
  apply List.map_congr_left; intro k hk
  rw [(t k hk).1,(t k hk).2]

#print axioms scan_ok
end WarmCore.Intake.Light.Bulk
