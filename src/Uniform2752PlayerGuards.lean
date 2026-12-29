import Uniform2752CoupledInstall
import Uniform2752PlayerPathKeepG

/-! The guards of PlayerGuards2752.md §§1 and 3.

§1, full deep domain:
* `AllSites Δ`: every site is in the domain (`siteOK` true everywhere).
* `Phys N l`: the site of `l` is below `min 2049 (N p · 2^(j+1))`, for a width `N` per position.
* `Closed S A C` and `Close S A l`: the least set closed under the three rules (sent location,
  unary predecessor, pair from two children) restricted to `S`.
* `phys_kid`: children of a physical location are physical.  `close_restrict`: on a physical
  location, closure over all locations equals closure over the physical ones (through
  `C' l = Phys N l → C l`).  `close_mono`: closure is monotone in the sends.
* `AvailSpec`: the constructor's availability is the full closure of the sends.
* `deepRow`, `added_row`, `added_rate`: at an added (non-physical) site of a position of width at
  least 16, the policy row is 2, whose rate is `⟨1, m, m⟩`.

§3, the fourth guard:
* `SignSplitKG`: `SignSplitK` that may also assume no genuine list hit (`¬ IGen`).
* `pay_cases_keep_gk`: `pay_cases_keep_g` with `SignSplitKG`.  The `IGen` split comes before the
  `RAsk` and `RSign` cases.  The bound is unchanged.
* `coupled_widen`: `Coupled` for an event `L` gives it for any `E` with `L → E` on the slots.
-/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (ActionRate actionTable2752 actionTable2752_valid)
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg words)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal
open Channel.Live

open _root_.Alias29.Contest
open Alias29.U2752.PlayerPath (hits hitPairs pair_count)




variable {sz : Sizes} {K : Type}

/-! ### §1 Full domain -/

def AllSites (Δ : Deep sz K) : Prop := ∀ j i, Δ.siteOK j i

def Valid (l : Loc) : Prop := l.2.2.2 ≤ Bottom.cap l.2.1

def Phys (N : Uniform2754.Calls.Wire.Position → ℕ) (l : Loc) : Prop :=
  l.2.2.1.val < min 2049 (N l.1 * 2^(l.2.1.val + 1))

def Full : Loc → Prop := fun _ => True

/-- The unary predecessor in the strict subcap case. -/
def next (l : Loc) (h : l.2.2.2.val < (Bottom.cap l.2.1).val) : Loc :=
  (l.1, l.2.1, l.2.2.1, ⟨l.2.2.2.val + 1, by have := (Bottom.cap l.2.1).isLt; omega⟩)

/-- The degree-zero child of row `j+1` in the nonterminal case. -/
def kid (l : Loc) (h : l.2.1.val < 45) (b : Bool) : Loc :=
  (l.1, ⟨l.2.1.val + 1, by have := l.2.1.property; omega⟩, Bottom.child l.2.2.1 b, 0)

def Closed (S A C : Loc → Prop) : Prop :=
  (∀ l, S l → Valid l → A l → C l) ∧
  (∀ l (h : l.2.2.2.val < (Bottom.cap l.2.1).val), S l → C (next l h) → C l) ∧
  (∀ l (hj : l.2.1.val < 45), S l → l.2.2.2 = Bottom.cap l.2.1 →
    C (kid l hj false) → C (kid l hj true) → C l)

def Close (S A : Loc → Prop) (l : Loc) : Prop := ∀ C : Loc → Prop, Closed S A C → C l

variable (N : Uniform2754.Calls.Wire.Position → ℕ)

theorem phys_next (l : Loc) (h : l.2.2.2.val < (Bottom.cap l.2.1).val) :
    Phys N l → Phys N (next l h) := id

theorem phys_kid (l : Loc) (h : l.2.1.val < 45) (b : Bool) : Phys N l → Phys N (kid l h b) := by
  intro ph
  unfold Phys at ph ⊢
  have e : N (kid l h b).1 * 2^((kid l h b).2.1.val + 1) = 2 * (N l.1 * 2^(l.2.1.val + 1)) := by
    show N l.1 * 2^(l.2.1.val + 1 + 1) = _
    rw [pow_succ]; ring
  rw [e]
  have lt := lt_of_lt_of_le ph (min_le_right _ _)
  have bt : b.toNat ≤ 1 := Bool.toNat_le b
  show (2 * l.2.2.1.val + b.toNat) % 2049 < _
  rw [lt_min_iff]
  constructor
  · exact Nat.mod_lt _ (by decide)
  · exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

theorem close_mono (S A B : Loc → Prop) (ab : ∀ l, A l → B l) :
    ∀ l, Close S A l → Close S B l := by
  intro l c C ⟨r1, r2, r3⟩
  exact c C ⟨fun l s v a => r1 l s v (ab l a), r2, r3⟩

/-- Any full closed set is physically closed. -/
theorem closed_of_full {A C : Loc → Prop} (c : Closed Full A C) : Closed (Phys N) A C :=
  ⟨fun l _ => c.1 l trivial, fun l h _ => c.2.1 l h trivial,
    fun l hj _ => c.2.2 l hj trivial⟩

/-- A physically closed set, extended by `Phys N l → C l`, is full closed. -/
theorem full_of_phys {A C : Loc → Prop} (c : Closed (Phys N) A C) :
    Closed Full A (fun l => Phys N l → C l) := by
  obtain ⟨r1, r2, r3⟩ := c
  refine ⟨fun l _ v a ph => r1 l ph v a, fun l h _ cn ph => r2 l h ph (cn (phys_next N l h ph)),
    fun l hj _ e c0 c1 ph => r3 l hj ph e (c0 (phys_kid N l hj false ph))
      (c1 (phys_kid N l hj true ph))⟩

theorem close_restrict (A : Loc → Prop) (l : Loc) (ph : Phys N l) :
    Close Full A l ↔ Close (Phys N) A l := by
  constructor
  · intro c C cc
    exact c _ (full_of_phys N cc) ph
  · intro c C cc
    exact c C (closed_of_full N cc)

/-- **Constructor certificate.**  Availability is the full closure of the processed sends. -/
def AvailSpec (Δ : Deep sz K) (sends : History sz → Loc → Prop) : Prop :=
  ∀ es l, Δ.avail es l = true ↔ Close Full (sends es) l

/-- The policy row at a deep location: the three special row-45 degrees, else row 2. -/
def deepRow (l : Loc) : Fin 14 :=
  if l.2.1.val = 45 ∧ l.2.2.2.val = 35 then 6
  else if l.2.1.val = 45 ∧ l.2.2.2.val = 34 then 7
  else if l.2.1.val = 45 ∧ l.2.2.2.val = 33 then 8
  else 2

theorem added_row (l : Loc) (w : 16 ≤ N l.1) (np : ¬ Phys N l) : deepRow l = 2 := by
  by_cases hj : l.2.1.val = 45
  · exfalso
    apply np
    unfold Phys
    rw [hj]
    have big : 2049 ≤ N l.1 * 2^(45 + 1) :=
      le_trans (by norm_num) (Nat.mul_le_mul_right (2^(45+1)) w)
    rw [min_eq_left big]
    exact l.2.2.1.isLt
  · unfold deepRow
    simp only [hj, false_and, if_false]

theorem added_rate (l : Loc) (w : 16 ≤ N l.1) (np : ¬ Phys N l) :
    actionTable2752 (deepRow l) = ⟨1, Uniform2754.Menu.m, Uniform2754.Menu.m⟩ := by
  rw [added_row N l w np]
  rfl

/-! ### §3 The fourth guard -/

/-- **Named input.**  `SignSplitK` that may also assume no genuine list hit. -/
def SignSplitKG (pg : Programs sz) (sk : SecretKey) (h : Hash)
    (p : Service sz (K × Coord)) (t : Raw sz Bool)
    (x : K × Coord → Label) (w : RunState sz (K × Coord) → ℚ)
    (Keep : Prop) (InputEvent : ℕ → Prop)
    (FirstInactiveIssue HigherUnavailable : Prop) (n : ℕ) : Prop :=
  Keep → 0 < w (real pg sk h p t n) → ¬ IGen sk p t x n →
    (¬ ∃ j < n, InputEvent j) →
    RSign pg sk h p t x n → FirstInactiveIssue ∨ HigherUnavailable

theorem signSplitKG_of_K (pg : Programs sz) (sk : SecretKey) (h : Hash)
    (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)
    (w : RunState sz (K × Coord) → ℚ) (Keep : Prop) (InputEvent : ℕ → Prop) (F H : Prop) (n : ℕ)
    (s : SignSplitK pg sk h p t x w Keep InputEvent F H n) :
    SignSplitKG pg sk h p t x w Keep InputEvent F H n :=
  fun kp pos _ ie rs => s kp pos ie rs

theorem coupled_widen (pg : Programs sz) (sk : SecretKey) (h : Hash)
    (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)
    (L E : ℕ → Prop) (n : ℕ) (le : ∀ i < n, L i → E i)
    (c : Coupled pg sk h p t x L n) : Coupled pg sk h p t x E n :=
  fun i hi ei q k es rel hz cn g ne => c i hi ei q k es rel hz cn g (fun l => ne (le i hi l))

theorem pay_cases_keep_gk {Ω : Type} [Fintype Ω] (n : ℕ) (pg : Ω → Programs sz)
    (hh : Ω → Fin (2^128) → Fin (2^128) → Hash) (pp : Ω → Service sz (K × Coord))
    (tt : Ω → Raw sz Bool) (xx : Ω → K × Coord → Label)
    (w : RunState sz (K × Coord) → ℚ) (w0 : ∀ z, 0 ≤ w z) (w1 : ∀ z, w z ≤ 1)
    (Keep : Ω → Fin (2^128) → Fin (2^128) → Prop)
    (InputEvent : Ω → Fin (2^128) → Fin (2^128) → ℕ → Prop)
    (FirstInactiveIssue HigherUnavailable InactiveVerify UpperFail InputEv OutputHit :
      Ω → Fin (2^128) → Fin (2^128) → Prop)
    (P : Ω → Fin (2^128) → Fin (2^128) → _root_.Alias29.U2754.DigestP.Point)
    (xs : Ω → Fin (2^128) → Fin (2^128) → List _root_.Alias29.U2754.Digest.Answer)
    (y : Ω → Fin (2^128) → Fin (2^128) → _root_.Alias29.U2754.Digest.Answer)
    (coupled : ∀ ω a s, Coupled (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) (InputEvent ω a s) n)
    (split : ∀ ω a s, SignSplitKG (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) w (Keep ω a s)
      (InputEvent ω a s) (FirstInactiveIssue ω a s) (HigherUnavailable ω a s) n)
    (descent : ∀ ω a s, DescentK (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) w (Keep ω a s)
      (InputEvent ω a s) (IGen (key a s) (pp ω) (tt ω) (xx ω) n) (InactiveVerify ω a s)
      (UpperFail ω a s) (InputEv ω a s) (OutputHit ω a s) (P ω a s) (xs ω a s) (y ω a s) n) :
    let W := fun ω a s => if Keep ω a s then w (real (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) n) else 0
    let R := fun ω a s => FirstInactiveIssue ω a s ∨ HigherUnavailable ω a s ∨
      InactiveVerify ω a s ∨ UpperFail ω a s
    let U := fun ω a s => ind (InputEv ω a s ∨ ∃ i < n, InputEvent ω a s i)
    let B := fun ω a s => OutputHit ω a s ∨
      Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event (P ω a s) (xs ω a s) (y ω a s)
    (∑ ω, ∑ a, ∑ s, W ω a s) ≤
      (∑ ω, ∑ a, ∑ s, ind (R ω a s)) + (∑ ω, ∑ a, ∑ s, U ω a s) +
        (∑ ω, ∑ a, ∑ s, ind (B ω a s)) +
        (2^128 : ℕ) * ∑ ω, (J (states (xx ω) (pp ω) (tt ω) n) : ℚ) := by
  intro W R U B
  apply pay (2^128) (fun ω => states (xx ω) (pp ω) (tt ω) n) W U R B
  intro ω a s
  have nR := ind_nn (R ω a s)
  have nU : 0 ≤ U ω a s := ind_nn _
  have nB := ind_nn (B ω a s)
  have nI := ind_nn (a.val ∈ la (states (xx ω) (pp ω) (tt ω) n) ∨
    s.val ∈ lh (states (xx ω) (pp ω) (tt ω) n))
  have wr := w1 (real (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) n)
  show (if Keep ω a s then _ else 0) ≤ _
  by_cases kp : Keep ω a s
  swap
  · rw [if_neg kp]; linarith
  rw [if_pos kp]
  by_cases pos : 0 < w (real (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) n)
  swap
  · linarith
  by_cases ie : ∃ j < n, InputEvent ω a s j
  · have u1 : U ω a s = 1 := ind_one (Or.inr ie)
    linarith
  have i := incl_real (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n w w0 w1
  have hU : ind (InputEv ω a s) ≤ U ω a s := by
    show ind _ ≤ ind _
    unfold ind
    by_cases e : InputEv ω a s
    · rw [if_pos e, if_pos (Or.inl e)]
    · rw [if_neg e]
      split <;> norm_num
  have hI : ind (IGen (key a s) (pp ω) (tt ω) (xx ω) n) =
      ind (a.val ∈ la (states (xx ω) (pp ω) (tt ω) n) ∨ s.val ∈ lh (states (xx ω) (pp ω) (tt ω) n)) := by
    unfold ind IGen
    rw [key_lo, key_hi]
  rw [hI] at i
  by_cases ig : IGen (key a s) (pp ω) (tt ω) (xx ω) n
  · have g1 : ind (IGen (key a s) (pp ω) (tt ω) (xx ω) n) = 1 := ind_one ig
    rw [hI] at g1
    have nJ : (0 : ℚ) ≤ (2^128 : ℕ) := by positivity
    nlinarith
  by_cases ra : RAsk (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n
  · have u1 : U ω a s = 1 :=
      ind_one (Or.inr (rask_input _ _ _ _ _ _ _ n (coupled ω a s) ra))
    linarith
  by_cases rs : RSign (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n
  · have r1 : ind (R ω a s) = 1 := by
      apply ind_one
      rcases split ω a s kp pos ig ie rs with f | f
      · exact .inl f
      · exact .inr (.inl f)
    linarith
  have z : ind (RAsk (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n ∨
      RSign (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n) = 0 := by
    unfold ind
    rw [if_neg (fun h => h.elim ra rs)]
  have r0 : ind (InactiveVerify ω a s ∨ UpperFail ω a s) ≤ ind (R ω a s) := by
    unfold ind
    by_cases e : InactiveVerify ω a s ∨ UpperFail ω a s
    · rw [if_pos e, if_pos (.inr (.inr e))]
    · rw [if_neg e]
      split <;> norm_num
  rw [z] at i
  have ag := agree_all (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n ig ra rs
  have dK := descent ω a s kp pos ig ie ag
  have v := svc_of_descent (pp ω) (tt ω) (xx ω) w w1 _ _ _ _ _ _ _ n
    (fun _ => dK) (U ω a s) hU (ind_nn _)
  linarith



#print axioms close_restrict
#print axioms close_mono
#print axioms added_rate
#print axioms coupled_widen
#print axioms pay_cases_keep_gk
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
