import Uniform2752FinalPExtMeterBound
import Uniform2754TransportBottomDriverUnderCap
import Uniform2752FinalPExtMeterRates

/-! The clocked tree, current-word fallback and total policy for the 2752 reader. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Stopped Stopped.Reader
open Windows RateAudit Counter92 Finset
open Projection (Coins frame)
open Outer.Joint.ExtMeter Outer.Joint.ExtMeterB
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000
variable {sz us : Sizes} {K : Type} {n L : ℕ}

/-- Padding ignores its answers. -/
def reads (j : Query) (t : Raw sz Bool) : ℕ → Raw sz Bool
  | 0 => t
  | a+1 => .ask j (fun _ => reads j t a)

theorem reads_safe (j : Query) (t : Raw sz Bool) (a : ℕ) (h : t.Safe L) :
    (reads j t a).Safe L := by
  induction a with
  | zero => exact h
  | succ _ ih => exact fun _ => ih

def pad (j : Query) (a : ℕ) : Raw sz Bool → Raw sz Bool
  | .done b => .done b
  | .ask r k => .ask r (fun v => pad j a (k v))
  | .sign m k => reads j (.sign m (fun v => pad j a (k v))) a

theorem pad_safe (j : Query) (a : ℕ) (t : Raw sz Bool) (h : t.Safe L) :
    (pad j a t).Safe L := by
  induction t generalizing L with
  | done => trivial
  | ask _ _ ih => exact fun v => ih v (h v)
  | sign m k ih =>
    rw [pad]
    apply reads_safe
    cases L with
    | zero => exact False.elim h
    | succ l => exact fun v => ih v (h v)

def unpack (dec : Option (Signature us) → Option (Signature sz)) : Raw sz Bool → Raw us Bool
  | .done b => .done b
  | .ask r k => .ask r (fun v => unpack dec (k v))
  | .sign m k => .sign m (fun v => unpack dec (k (dec v)))

theorem unpack_safe (dec : Option (Signature us) → Option (Signature sz))
    (t : Raw sz Bool) (h : t.Safe L) : (unpack dec t).Safe L := by
  induction t generalizing L with
  | done => trivial
  | ask _ _ ih => exact fun v => ih v (h v)
  | sign m k ih =>
    cases L with
    | zero => exact False.elim h
    | succ l => exact fun v => ih (dec v) (h (dec v))

def priced (j : Query) (dec : Option (Signature us) → Option (Signature sz))
    (pg : Programs sz) (adv : Adversary sz) (tp : Coins) (pk : PublicKey) (q : ℕ) :=
  reads j (unpack dec (pad j 3115008 (compile pg (underCap adv q) tp pk))) 4

theorem priced_safe (j : Query) (dec : Option (Signature us) → Option (Signature sz))
    (pg : Programs sz) (adv : Adversary sz) (tp : Coins) (pk : PublicKey) (q : ℕ)
    (perm : permitted q L) : (priced j dec pg adv tp pk q).Safe L :=
  reads_safe _ _ _ (unpack_safe _ _ (pad_safe _ _ _ (under_safe pg tp adv pk q L perm)))

/-- The fixed channel provides the sign and frame fields. Only a missing
partial lookup consults the current tape word. -/
def current (base : Channel sz (K × Coord))
    (rule : History sz → Query → View (K × Coord) → Option (BitVec 256))
    (d : Tape n) : Channel sz (K × Coord) :=
  { base with other := fun es r v =>
      (rule es r v).getD (if h : es.length < n then BitVec.ofFin (d ⟨es.length,h⟩) else 0) }

theorem current_timed (base : Channel sz (K × Coord))
    (rule : History sz → Query → View (K × Coord) → Option (BitVec 256)) :
    Timed (n := n) (current base rule) 0 := by
  constructor
  intro i es h d e he
  refine ⟨rfl, rfl, rfl, ?_⟩
  funext r v
  have eq : es.length = i.val := (h.trans (Nat.zero_add _))
  have lt : es.length < n := by omega
  have hi : (⟨es.length, lt⟩ : Fin n) = i := Fin.ext eq
  simp only [current, dif_pos lt, hi, he]

/-- A physical classifier proposes a table index, a fee gate and a target. -/
structure Bid where
  row : Fin 14
  active : Bool
  target : Answer → Prop

def Bid.rate (b : Bid) : ActionRate :=
  let r := actionTable2752 b.row
  if b.active then r else {r with fee := 0}

theorem Bid.valid (b : Bid) : b.rate.Valid := by
  have h := actionTable2752_valid b.row
  unfold rate
  dsimp only
  split
  · exact h
  · exact ⟨le_rfl, h.1.trans h.2.1, h.2.2.1, h.2.2.2.1,
      (add_le_add h.1 le_rfl).trans h.2.2.2.2⟩

def incidence (p : Answer → Prop) :=
  avg singleDraw (fun z => ENNReal.ofReal (flag (p z) : ℝ))

def guarded (b : Bid) : StepChoice Unit :=
  ⟨b.rate, if incidence b.target ≤ ENNReal.ofReal (b.rate.hit : ℝ)
    then b.target else fun _ => False, fun _ => ()⟩

theorem mark_of_bound (b : Bid)
    (h : incidence b.target ≤ ENNReal.ofReal (b.rate.hit : ℝ)) :
    (guarded b).mark = b.target := by
  simp only [guarded, if_pos h]

def blank (i : Fin 14) : StepChoice Unit :=
  ⟨actionTable2752 i, fun _ => False, fun _ => ()⟩

def ValidChoice (e : ℕ) (c : StepChoice Unit) : Prop :=
  c.rate.Valid ∧ c.rate.k ≤ e+1 ∧ incidence c.mark ≤ ENNReal.ofReal (c.rate.hit : ℝ)

theorem blank_valid (e : ℕ) (i : Fin 14) (h : (actionTable2752 i).k ≤ e+1) :
    ValidChoice e (blank i) := by
  refine ⟨actionTable2752_valid i, h, ?_⟩
  simp [incidence, blank, flag, avg]

theorem guard_valid (e : ℕ) (b : Bid) (h : b.rate.k ≤ e+1) :
    ValidChoice e (guarded b) := by
  refine ⟨b.valid, h, ?_⟩
  by_cases ok : incidence b.target ≤ ENNReal.ofReal (b.rate.hit : ℝ)
  · rw [mark_of_bound b ok]
    exact ok
  · simp only [guarded, if_neg ok]
    simp [incidence, flag, avg]

abbrev Classifier (sz : Sizes) (K : Type) :=
  ℕ → History sz → (K × Coord → Bool) → Query → Bid

def act (j : Query) (classify : Classifier sz K) (e : ℕ) : Snapshot sz K → StepChoice Unit
  | none => blank 11
  | some ((.ask r _, es), rel) =>
    if (frame r).isSome then blank 0
    else if r = j then blank 6
    else if (cached r es).isSome then blank 0
    else if (classify e es rel r).rate.k ≤ e+1 then guarded (classify e es rel r)
    else blank 0
  | some ((.sign _ _, _), _) => blank 0
  | some ((.done _, _), _) => blank 0

theorem act_valid (j : Query) (classify : Classifier sz K) (e : ℕ) (s : Snapshot sz K) :
    ValidChoice e (act j classify e s) := by
  have a : ValidChoice e (blank 0) := blank_valid _ _ (show 1 ≤ e+1 by omega)
  have b : ValidChoice e (blank 6) := blank_valid _ _ (show 1 ≤ e+1 by omega)
  rcases s with _ | ⟨⟨pg, es⟩, rel⟩
  · exact blank_valid _ _ (Nat.zero_le _)
  cases pg with
  | done | sign => exact a
  | ask r k =>
    rw [act]
    split
    · exact a
    split
    · exact b
    split
    · exact a
    split
    · exact guard_valid _ _ ‹_›
    · exact a

def policy (x : K × Coord → Label) (j : Query) (classify : Classifier sz K) :
    ExtPolicy sz K Unit where
  x := x
  initMem := ()
  choose _ := act j classify
  valid _ e s := (act_valid j classify e s).1
  budget _ e s := (act_valid j classify e s).2.1
  incidence _ e s := (act_valid j classify e s).2.2
  idle_none _ _ := ⟨rfl, fun _ h => h, fun _ => rfl⟩
  idle_frame _ e pg es rel h := by
    have z : act j classify e (some ((pg, es), rel)) = blank 0 := by
      cases pg with
      | done | sign => rfl
      | ask r k =>
        change (frame r).isSome = true at h
        rw [act, if_pos h]
    rw [z]
    exact ⟨rfl, fun _ f => f, fun _ => rfl⟩

end
end Uniform2754.Compiler.Tape.ReaderService
