import RetainRankDispatch2752
import RetainRankLimbs2752
import RetainRankMerge2752
import RetainRenderProof2752

namespace RetainPacked2752.RankLimbs
open RetainBatch2752 Finset
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Sweep (vectorValue vectorPrice)
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 800000

theorem fits_part (V : Vec) (j n : ℕ) : fitsVec (part V j) (2^590) n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fitsVec, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.le_of_lt (Nat.mod_lt _ (by positivity : 0 < (2:ℕ)^590)), ih⟩

def vector (u d q : ℕ) (a : Row) (V : Vec) :=
  let K := count a.n V
  let c := a.k+a.n
  if a.k+a.x+a.n ≤ q ∧ 2 < K ∧ (a.n+1+(c+1))*K < (a.n+1)*(c+1) then
    emitAll q c a.window ((den u d)^(q-a.n) * (16*Alias29.FastRows.radix d)^(q-c)) K
      (fun j => cachedBill u d a.k a.n a.inc a.seen (part V j))
  else RankDot.vector u d q a V

def singleAt (u d k n : ℕ) (i j : Bool) (e : ℕ) (h : Bool) (t : Fin 4) :=
  if e < n+1 then
    if n ≤ 5 then RankDispatch.readAt u d k e (n-e) i j h t
    else matrix true u d e (n-e) i j h t.val * stretch d k
  else 0

def fallback (u b q : ℕ) (a : Row) (V : Vec) : Batch Output :=
  if a.k+a.x+a.n ≤ q then
    if fitsVec V (2^590) (a.n+1) then
      RankDispatch.rowAt u b q a.n a.window a.inc a.seen V
    else if fitsVec V (2^1180-1) (a.n+1) then
      RankDispatch.splitAt u b q a.n a.window a.inc a.seen V
    else
      RankDot.allTags q (a.k+a.n) a.n a.window V
        ((den u b)^(q-a.n) * (16*Alias29.FastRows.radix b)^(q-(a.k+a.n)))
        (singleAt u b a.k a.n a.inc a.seen)
  else []

def shortVector (u d q : ℕ) (a : Row) (V : Vec) :=
  let K := count a.n V
  let c := a.k+a.n
  if a.k+a.x+a.n ≤ q ∧ 2 < K ∧ (a.n+1+(c+1))*K < (a.n+1)*(c+1) then
    emitAll q c a.window ((den u d)^(q-a.n) * (16*Alias29.FastRows.radix d)^(q-c)) K
      (fun j => RankDispatch.billAt u d a.k a.n a.inc a.seen (part V j))
  else fallback u d q a V

theorem shortVector_eq (ok : RankDispatch.BooksValid) : shortVector = vector := by
  have single : singleAt = RankDot.oneBill := by
    funext u d k n i j e h t
    simp only [singleAt, RankDot.oneBill, RankDispatch.readAt_eq ok]
  have fb : fallback = RankDot.vector := by
    funext u b q a V
    simp only [fallback, RankDot.vector, single, RankDispatch.rowAt_eq ok, RankDispatch.splitAt_eq ok]
  funext u d q a V
  simp only [shortVector, vector, fb, RankDispatch.billAt_eq ok]

theorem vector_eq (u d q : ℕ) (F : Price) (hd : d ≤ 7) (hq : q ≤ 28) (a : Row) (V : Vec) :
    value (priceAt F) (vector u d q a V) =
      dot (vectorPrice u d q F a) V (a.n+1) := by
  unfold vector
  dsimp only
  split
  next h =>
    rw [emitAll_eq, ← dot_eq]
    refine sum_congr rfl fun j _ => congrArg (fun x => 2^(590*j)*x) ?_
    rw [← vectorValue u d q F hd hq, emitVec, if_pos h.1, if_pos (fits_part V j (a.n+1)),
      emitRow, cachedBill_eq]
    rfl
  next =>
    rw [RankDot.vector_eq, cachedVec_eq]
    exact vectorValue u d q F hd hq a V

theorem rows_eq (u d q : ℕ) (F : Price) (hd : d ≤ 7) (hq : q ≤ 28) (xs : Batch Column) :
    value (priceAt F) (bundle rowIndex 26 (vector u d q) xs) =
      value (priceAt F) (renderRows u d q xs) := by
  rw [renderRows, bundle_eq _ _ _ _ _ _ (fun a => a.n+1) (vector_eq u d q F hd hq),
    bundle_eq _ _ _ _ _ _ (fun a => a.n+1) (vectorValue u d q F hd hq)]

end RetainPacked2752.RankLimbs
