-- Terminal instance of the generic block-fold library (amine-s1, CH37): blockApply = countRun, Step = TaggedCount, Reach over
-- the load-six fee words (terminal16/32/64 from Rec16/32/64.valid), countRun monotone in the next-day vector, down-rounding lemmas
-- (dn50, signedUp), and reach_taggedOK / reach_bill linking a Reach chain to TaggedOK and TaggedOK.bill.
-- Replayed on the shared machine: all goals proved, axioms [propext, Classical.choice, Quot.sound] (prodDn_le: propext).
import Mathlib.Tactic
import Uniform2754ChainRadiusProofJointShiftLightSixRecAll
import Uniform2754ChainRadiusProofJointShiftLightSixSeed
import Uniform2754ChainRadiusProofJointShiftLightSixTransfer
import Uniform2754ChainRadiusProofJointShiftLightSixWideLemma
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset
namespace Reuse
namespace Later
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)
namespace Six

/-! ### 1. State and value vectors

A block is entered in a state `(k, h, f)`: `k` virtual companions, `h` the carried flag, `f` the follow-alongs at entry
(`Window` = `<k, x, y, z, 0, ty, tz>`; `f` is the adversary's choice and is not carried). Between blocks only the value vector
`V : (h, k) -> N` is carried (`CountFee = Bool -> N -> N`). -/
abbrev Vec := CountFee

/-- Pointwise order on value vectors. -/
def Vle (F G : Vec) : Prop := ∀ h k, F h k ≤ G h k

theorem Vle_refl (F : Vec) : Vle F F := fun _ _ => le_rfl
theorem Vle_trans {F G H : Vec} (a : Vle F G) (b : Vle G H) : Vle F H := fun h k => (a h k).trans (b h k)

/-! ### 2. Rounding primitives (up50 etc. are in SixWideLemma: round UP to a 50-bit mantissa)

Signed sums need the opposite direction on negative terms. -/
def dn50 (n : ℕ) : ℕ :=
  if n < 2 ^ 50 then n else
    let x := n.log2 + 1 - 50
    (n / 2 ^ x) * 2 ^ x
theorem dn50_le (n : ℕ) : dn50 n ≤ n := by
  unfold dn50
  split_ifs with h
  · exact le_rfl
  · exact Nat.div_mul_le_self _ _
def mulDn (a b : ℕ) : ℕ := dn50 (a * b)
def addDn (a b : ℕ) : ℕ := dn50 (a + b)
def prodDn (xs : List ℕ) : ℕ := xs.foldl mulDn 1
def sumDn (xs : List ℕ) : ℕ := xs.foldl addDn 0
theorem foldMulDn_le (xs : List ℕ) : ∀ acc, xs.foldl mulDn acc ≤ acc * xs.prod := by
  induction xs with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, List.prod_cons]
    calc xs.foldl mulDn (mulDn acc x) ≤ mulDn acc x * xs.prod := ih _
      _ ≤ (acc * x) * xs.prod := Nat.mul_le_mul_right _ (dn50_le _)
      _ = acc * (x * xs.prod) := by rw [Nat.mul_assoc]
theorem prodDn_le (xs : List ℕ) : prodDn xs ≤ xs.prod := by
  have := foldMulDn_le xs 1
  simpa [prodDn] using this
theorem foldAddDn_le (xs : List ℕ) : ∀ acc, xs.foldl addDn acc ≤ acc + xs.sum := by
  induction xs with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, List.sum_cons]
    calc xs.foldl addDn (addDn acc x) ≤ addDn acc x + xs.sum := ih _
      _ ≤ (acc + x) + xs.sum := Nat.add_le_add_right (dn50_le _) _
      _ = acc + (x + xs.sum) := by rw [Nat.add_assoc]
theorem sumDn_le (xs : List ℕ) : sumDn xs ≤ xs.sum := by
  have := foldAddDn_le xs 0
  simpa [sumDn] using this
/-- A signed sum bounded above: positive terms rounded up, negative terms rounded down. -/
def signedUp (pos neg : List ℕ) : ℤ := (sumUp pos : ℤ) - (sumDn neg : ℤ)
theorem signedUp_ge (pos neg : List ℕ) : (pos.sum : ℤ) - neg.sum ≤ signedUp pos neg := by
  have h1 : pos.sum ≤ sumUp pos := sumUp_ge pos
  have h2 : sumDn neg ≤ neg.sum := sumDn_le neg
  unfold signedUp
  have h1' : (pos.sum : ℤ) ≤ (sumUp pos : ℤ) := by exact_mod_cast h1
  have h2' : (sumDn neg : ℤ) ≤ (neg.sum : ℤ) := by exact_mod_cast h2
  omega
/-- Rounding a value vector upward, entry by entry. -/
def roundVec (F : Vec) : Vec := fun h k => up50 (F h k)
theorem Vle_roundVec (F : Vec) : Vle F (roundVec F) := fun h k => up50_ge _
#print axioms signedUp_ge
#print axioms prodDn_le

/-! ### 3. One block as a step

`blockApply u b q F h w` is the value at entry window `w` after one block of kind `(u, b)` with the next-day vector `F`:
exactly `countRun` (arrival matrix `incomingWord u b q w (e + (q+1) l)` times the thinning rate summed against `F`).
`Step u b q F G` says the stored vector `G` dominates the block applied to `F` at every window: this is `TaggedCount`. -/
def blockApply (u b q : ℕ) (F : Vec) (h : Bool) (w : Paired.Window) : ℕ := countRun u b q F h w

def Step (u b q : ℕ) (F G : Vec) : Prop := TaggedCount u b q F G

/-- `countRun` is monotone in the next-day vector: every term is a product of nonnegative numbers with `F`. -/
theorem countRun_mono (u b q : ℕ) {F F' : Vec} (hF : Vle F F') (h : Bool) (w : Paired.Window) :
    countRun u b q F h w ≤ countRun u b q F' h w := by
  unfold countRun lineCost dot
  simp only [sumTo_eq]
  refine Finset.sum_le_sum fun n _ => ?_
  split_ifs
  · gcongr <;> exact hF _ _
  · exact le_rfl
#print axioms countRun_mono

/-- Monotone in the vector: a larger value-to-go gives a larger block value. -/
theorem blockApply_mono (u b q : ℕ) {F F' : Vec} (hF : Vle F F') (h : Bool) (w : Paired.Window) :
    blockApply u b q F h w ≤ blockApply u b q F' h w :=
  countRun_mono u b q hF h w

/-- Dominance: a step from a smaller vector holds if it holds from a larger one. -/
theorem step_mono_left {u b q : ℕ} {F F' G : Vec} (hF : Vle F F') (s : Step u b q F' G) : Step u b q F G :=
  fun k x y z hk ty tz h hy hz => (countRun_mono u b q hF h _).trans (s k x y z hk ty tz h hy hz)
/-- A step into a smaller vector holds into a larger one. -/
theorem step_mono_right {u b q : ℕ} {F G G' : Vec} (hG : Vle G G') (s : Step u b q F G) : Step u b q F G' :=
  fun k x y z hk ty tz h hy hz => (s k x y z hk ty tz h hy hz).trans (hG h _)

/-! ### 4. Chains and checkpoints

`Chain u q bs V`: block kinds `bs` (e.g. `[6,5,4,3,2,1]`) and a sequence of vectors with each step valid.
`Reach u q bs F G`: some chain starts at `F` and ends at `G`. -/
def Chain (u q : ℕ) (bs : List ℕ) (V : ℕ → Vec) : Prop :=
  ∀ m (hm : m < bs.length), Step u (bs.getD m 0) q (V m) (V (m + 1))

def Reach (u q : ℕ) (bs : List ℕ) (F G : Vec) : Prop :=
  ∃ V : ℕ → Vec, V 0 = F ∧ V bs.length = G ∧ Chain u q bs V

theorem reach_nil (u q : ℕ) (F : Vec) : Reach u q [] F F :=
  ⟨fun _ => F, rfl, rfl, fun m hm => absurd hm (by simp)⟩

/- Checkpoint and dominance lemmas (reach_append, reach_mono) are proved for any kernel in Uniform2754BlockFoldGeneric.lean; the Six copies were deleted. -/

/-! ### 5. First instance: Terminal, load six (what is already checked) -/
theorem terminal16 : Reach 16 6 [6, 5, 4, 3, 2, 1] sixSeed (Rec16.fees 6) := by
  refine ⟨Rec16.fees, rfl, rfl, fun m hm => ?_⟩
  have h6 : m < 6 := by simpa using hm
  interval_cases m
  · exact Rec16.valid 0 h6
  · exact Rec16.valid 1 h6
  · exact Rec16.valid 2 h6
  · exact Rec16.valid 3 h6
  · exact Rec16.valid 4 h6
  · exact Rec16.valid 5 h6
theorem terminal32 : Reach 32 6 [6, 5, 4, 3, 2, 1] sixSeed (Rec32.fees 6) := by
  refine ⟨Rec32.fees, rfl, rfl, fun m hm => ?_⟩
  have h6 : m < 6 := by simpa using hm
  interval_cases m
  · exact Rec32.valid 0 h6
  · exact Rec32.valid 1 h6
  · exact Rec32.valid 2 h6
  · exact Rec32.valid 3 h6
  · exact Rec32.valid 4 h6
  · exact Rec32.valid 5 h6
theorem terminal64 : Reach 64 6 [6, 5, 4, 3, 2, 1] sixSeed (Rec64.fees 6) := by
  refine ⟨Rec64.fees, rfl, rfl, fun m hm => ?_⟩
  have h6 : m < 6 := by simpa using hm
  interval_cases m
  · exact Rec64.valid 0 h6
  · exact Rec64.valid 1 h6
  · exact Rec64.valid 2 h6
  · exact Rec64.valid 3 h6
  · exact Rec64.valid 4 h6
  · exact Rec64.valid 5 h6
/-! ### 6. Entry and the bill (SixTransfer.lean:69 TaggedOK, :142 ReadyEnd, :192 bill)

Nothing is redefined: `TaggedOK q i W P` already says `W 0` dominates the entry rows (`seed`, `now`) and that `W m -> W (m+1)` is a
`TaggedCount` step for `m < 6`, i.e. exactly `Reach (Event.width i) q [6,5,4,3,2,1] (W 0) (W 6)`. The entry vector (`rootMix`, the
Binomial(n, 1/u) mixture over k with h = false) is what `price`/`countStage` (SixTransfer.lean:60-64) evaluate on the top vector `W 6`.
So the library statement is: a `Reach` chain from a `ReadyEnd` vector gives a `TaggedOK`, and `bill` turns it into the price. -/
theorem reach_taggedOK {q : ℕ} {Z : WideFinal.SmallLane.Panel} (ok : WideFinal.SmallLane.Prices q Z) (lo : 3 ≤ q) (hi : q ≤ 6)
    {V : CountFee} (cert : TaggedOK.ReadyEnd q Z V) (i : Fin 3) {G : CountFee}
    (r : Reach (Event.width i) q [6, 5, 4, 3, 2, 1] V G) :
    ∃ W : Counter, W 0 = V ∧ W 6 = G ∧ TaggedOK q i W (firstPrice V) := by
  obtain ⟨W, h0, h6, ch⟩ := r
  refine ⟨W, h0, h6, ?_⟩
  refine TaggedOK.readyInvoice ok lo hi cert i W h0 ?_
  intro m hm
  have := ch m (by simpa using hm)
  interval_cases m <;> exact this

/-- The same for the three widths at once, ending in the per-width bounds that `TaggedOK.bill` sums (`v i p` in 1e-9 uG units). -/
theorem reach_bill {q : ℕ} {Z : WideFinal.SmallLane.Panel} (ok : WideFinal.SmallLane.Prices q Z) (t : Fin 28) (hq : q = t.val + 1) (lo : 3 ≤ q) (hi : q ≤ 6)
    {V : Fin 3 → CountFee} (cert : ∀ i, TaggedOK.ReadyEnd q Z (V i)) {G : Fin 3 → CountFee}
    (r : ∀ i, Reach (Event.width i) q [6, 5, 4, 3, 2, 1] (V i) (G i))
    (H : Thresholds) (v : Fin 3 → Fin 8 → ℕ)
    (price_le : ∀ i (W : Counter), W 0 = V i → W 6 = G i → ∀ p : Fin 8,
      scaled t (H i t).1 (H i t).2 i W (firstPrice (V i)) p.val ≤ (v i p : ℚ) / 10 ^ 9) :
    (∑ p ∈ range 8, subtotal grid H t p) ≤ ∑ i, ∑ p, ((v i p : ℚ) / 10 ^ 9) := by
  choose W h0 h6 hT using fun i => reach_taggedOK ok lo hi (cert i) i (r i)
  have hT' : ∀ i, TaggedOK (t.val + 1) i (W i) (firstPrice (V i)) := fun i => hq ▸ hT i
  have wb : ∀ i, TaggedOK.WidthBound t H i (W i) (firstPrice (V i)) (v i) :=
    fun i => ⟨hT' i, fun p => price_le i (W i) (h0 i) (h6 i) p⟩
  exact TaggedOK.bill t H W (fun i => firstPrice (V i)) v wb

#print axioms terminal16
#print axioms reach_taggedOK
#print axioms reach_bill

/- Still to state for the instance: the entry vector (rootMix = Binomial(n, 1/u) over k, h = false) applied to the top vector gives
`lossInitial`, and `TaggedOK.bill` (SixTransfer) turns the top vector into `joined 5`/`measured 5`. The eight-block shape is the
`Reach` chain for b = 6,...,1 plus the seed (b = 7, onLast) and the end entries (`sixEntry`). -/

end Six
end Later
end Reuse
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
