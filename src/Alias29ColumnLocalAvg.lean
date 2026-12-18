import Alias29ColumnLocalPay
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 310000
set_option maxRecDepth 2900
set_option exponentiation.threshold 10000
variable {S : Type} (w : Env S) (h : Hash) (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
open Stopped Windows RateAudit Experiment
variable (a : Player) (Q L : ℕ) (s : S) (pk : PublicKey) (g : Game Answer)
variable (dec : BitVec 256 → Option Answer)
def saltSupply := tab (fun (_ : Message) => (config g).r0Dist)
def takeEV (f : Starts → DigTab → ℝ≥0∞) :=
  expectedValue (saltSupply g) (fun r => expectedValue (ST dec) (f r))

namespace Local
structure LocalTest (G : Starts → DigTab → Hash) (credit : Starts → DigTab → ℝ≥0∞)
    (aux : View → ℝ≥0∞) (r : Starts) (T : DigTab) : Prop where
  kg : evalWithAnswerFn (G r T) (machinePrograms candidate .keygen sk) = some pk
  mirror : OnPath w (G r T) sk (config g) r T (a pk) 0 s
  paid : ∀ m, 1 ≤ usedAt (G r T) sk m
  fix : let b := lastView w (config g) r T a Q L s pk
        remainder w (G r T) sk (config g) r T pk g b → credit r T ≤ aux {b with otherBad := false}

def wonAt (G : Starts → DigTab → Hash) (credit : Starts → DigTab → ℝ≥0∞)
    (r : Starts) (T : DigTab) :=
  ind (succeeds a sk Q (G r T) w.coins) * credit r T

variable (row : Row)
def assess (law : 𝒮[accDist (config g)] = 𝒮[decodeLaw dec]) (perm : permitted (Q-2) L)
    (G : Starts → DigTab → Hash) (credit : Starts → DigTab → ℝ≥0∞)
    (aux : View → ℝ≥0∞) (small : ∀ c, aux c ≤ 1)
    (fixed : ∀ b e : List Answer, b.length = L → e.length = row.cap →
      Fixed g (opponent w a pk s).player (Q-2) L (observedCore aux) b e)
    (retry : Starts → DigTab → ℝ≥0∞)
    (factor : ∀ r ∈ support (saltSupply g), ∀ T ∈ support (ST dec),
      credit r T ≤ 1 ∧ (retry r T = 1 ∨ LocalTest w sk a Q L s pk g G credit aux r T)) :
    Comparison g (opponent w a pk s).player (Q-2) L row
      (takeEV g dec (wonAt w sk a Q G credit) - takeEV g dec retry) where
  aux := observedCore aux
  small _ _ _ := small _
  fixed := fixed
  cover := by
    refine le_trans ?_ (tables_le g (decodeLaw dec) (opponent w a pk s).player (Q-2) L row law aux small)
    rw [tsub_le_iff_right]
    change takeEV g dec (wonAt w sk a Q G credit) ≤
      takeEV g dec (fun r T => dividend w r T a Q L s pk g aux) + takeEV g dec retry
    unfold takeEV
    rw [←expectedValue_add]
    apply expectedValue_mono_of_support
    intro r hr
    rw [←expectedValue_add]
    apply expectedValue_mono_of_support
    intro T ht
    obtain ⟨le,ex|f⟩ := factor r hr T ht
    · rw [ex]
      exact le_trans (mul_le_one' (ind_le_one _) le) (le_add_left le_rfl)
    exact (premium w (G r T) sk r T a Q L s pk g aux (credit r T) perm f.kg f.mirror f.paid le f.fix).trans (le_add_right le_rfl)
#print axioms assess
end Local
end
end Short2755.Primary.RootGame.Alias29.External.Projection
