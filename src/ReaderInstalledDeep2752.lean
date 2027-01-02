import Uniform2752ReaderDeepLaw
import Uniform2752CoupledTables
import ReaderWriterLaunch2752

/-! Read the genuine nonseed cells in dependency order. ReaderInstalledProducer2752 §2. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.ReaderService.Account (deepOperand)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

def proto (u : Loc → Lab) : Deep CappedWriter.size Empty where
  siteOK _ _ := True
  avail _ _ := false
  U := u
  D _ _ := 0
  bg _ := 0
  other _ _ _ := none
  grant _ _ _ := false
  sign _ _ _ := none

def form (l : Loc) := kind (proto fun _ => 0) l
def height (l : Loc) := 36 * (45 - l.2.1.val) + (35 - l.2.2.2.val)
def operands (u : Loc → Lab) (l : Loc) := gen (proto u) l
def packet (u : Loc → Lab) (l : Loc) := deepQuery (l,operands u l)

def deepInputs (l : Loc) : List Loc :=
  match form l with
  | .unary a => [a]
  | .pair a b => [a,b]
  | .seed | .out => []

theorem operands_update_of_not_input (u : Loc → Lab) (l : Loc) (y : Lab) (r : Loc)
    (off : l ∉ deepInputs r) : operands (Function.update u l y) r = operands u r := by
  unfold operands gen
  have old : kind (proto u) r = form r := rfl
  have new : kind (proto (Function.update u l y)) r = form r := rfl
  simp only [old, new]
  cases shape : form r with
  | seed | out => rfl
  | unary a =>
    have diff : a ≠ l := fun same => off (by simp [deepInputs, shape, same])
    rw [Function.update_of_ne diff]
  | pair a b =>
    have left : a ≠ l := fun same => off (by simp [deepInputs, shape, same])
    have right : b ≠ l := fun same => off (by simp [deepInputs, shape, same])
    rw [Function.update_of_ne left, Function.update_of_ne right]

theorem miss_ne_none_of_hidden_input {sz : Sizes} {K : Type} (Δ : Deep sz K)
    (es : History sz) (c : DCell) (l : Loc) (shape : kind Δ c.1 = form c.1)
    (input : l ∈ deepInputs c.1) (hidden : Δ.avail es l = false) : miss Δ es c ≠ none := by
  unfold miss
  rw [shape]
  cases cell : form c.1 with
  | seed | out => simp [deepInputs, cell] at input
  | unary a =>
    have same : l = a := by simpa [deepInputs, cell] using input
    subst l
    simp [hidden]
  | pair a b =>
    have same : l = a ∨ l = b := by simpa [deepInputs, cell] using input
    rcases same with rfl | rfl
    · simp [hidden]
    · by_cases left : Δ.avail es a = true <;> simp [left, hidden]

theorem unary_lt {l a : Loc} (e : form l = .unary a) :
    height a < height l := by
  have cap := (Bottom.cap l.2.1).isLt
  unfold form kind at e
  split_ifs at e <;> cases e
  simp only [height]
  omega

theorem pair_lt {l a b : Loc} (e : form l = .pair a b) :
    height a < height l ∧ height b < height l := by
  unfold form kind at e
  split_ifs at e <;> cases e
  simp only [height,Fin.val_zero]
  constructor <;> omega

theorem operands_eq {u v : Loc → Lab} {l : Loc}
    (eq : ∀ a, height a < height l → u a = v a) :
    operands u l = operands v l := by
  unfold operands gen
  have hu : kind (proto u) l = form l := rfl
  have hv : kind (proto v) l = form l := rfl
  rw [hu,hv]
  cases e : form l with
  | unary a => exact Prod.ext (eq a (unary_lt e)) rfl
  | pair a b => exact Prod.ext (eq a (pair_lt e).1) (eq b (pair_lt e).2)
  | seed | out => rfl

variable (S : Loc → BitVec 256) (h : Hash)

def reply (u : Loc → Lab) (l : Loc) : BitVec 256 :=
  if form l = .seed then S l else if form l = .out then 0 else h (packet u l)

theorem reply_eq {u v : Loc → Lab} {l : Loc}
    (eq : ∀ a, height a < height l → u a = v a) :
    reply S h u l = reply S h v l := by
  unfold reply packet
  rw [operands_eq eq]

def computeStep (l : Loc) (recall : ∀ a, height a < height l → Lab) : Lab :=
  deepOperand l (reply S h (fun a => if e : height a < height l then recall a e else 0) l).toFin

def U : Loc → Lab :=
  (measure height).wf.fix (C := fun _ => Lab) (computeStep S h)

theorem unfoldU (l : Loc) :
    U S h l = deepOperand l (reply S h (U S h) l).toFin := by
  change (measure height).wf.fix (C := fun _ => Lab) (computeStep S h) l = _
  rw [WellFounded.fix_eq]
  change computeStep S h l (fun a _ => U S h a) = _
  unfold computeStep
  rw [reply_eq S h (v := U S h) (l := l) (u := fun a =>
    if e : height a < height l then U S h a else 0) (fun a ha => dif_pos ha)]

def base : Deep CappedWriter.size Empty :=
  { proto (U S h) with bg := h, D := fun l _ => reply S h (U S h) l }

theorem prescribed : Prescribed (base S h) h := by
  apply prescribed_canon
  intro l out seed
  change form l ≠ .out at out
  change form l ≠ .seed at seed
  change reply S h (U S h) l = h (packet (U S h) l)
  rw [reply,if_neg seed,if_neg out]

theorem labels_eq_below (g : Hash) (limit : ℕ)
    (same : ∀ l, height l < limit → form l ≠ .out → form l ≠ .seed →
      h (packet (U S h) l) = g (packet (U S h) l)) :
    ∀ l, height l < limit → U S h l = U S g l := by
  intro l
  refine (measure height).wf.induction l ?_
  intro l ih below
  have step : reply S h (U S h) l = reply S g (U S h) l := by
    unfold reply
    split_ifs with seed out
    · rfl
    · rfl
    · exact same l below out seed
  have prior (a : Loc) (ha : height a < height l) : U S h a = U S g a :=
    ih a ha (ha.trans below)
  rw [unfoldU S h l, unfoldU S g l, step, reply_eq S g (l := l) prior]

theorem labels_eq (g : Hash)
    (same : ∀ l, form l ≠ .out → form l ≠ .seed →
      h (packet (U S h) l) = g (packet (U S h) l)) :
    U S h = U S g := by
  funext l
  exact labels_eq_below S h g (height l + 1) (fun a _ => same a) l (Nat.lt_succ_self _)

/-- Editing a location's own block leaves its prescribed packet address unchanged. -/
theorem packet_eq_of_off_location (g : Hash) (l : Loc)
    (keep : ∀ c : DCell, c.1 ≠ l → h (deepQuery c) = g (deepQuery c)) :
    packet (U S h) l = packet (U S g) l := by
  have prior (a : Loc) (ha : height a < height l) : U S h a = U S g a := by
    refine labels_eq_below S h g (height l) ?_ a ha
    intro b hb _ _
    exact keep (b, operands (U S h) b) (fun same => (lt_irrefl _ : ¬ height l < height l) (same ▸ hb))
  unfold packet
  rw [operands_eq prior]

#print axioms operands_update_of_not_input
#print axioms miss_ne_none_of_hidden_input
#print axioms unary_lt
#print axioms pair_lt
#print axioms operands_eq
#print axioms reply_eq
#print axioms unfoldU
#print axioms prescribed
#print axioms labels_eq_below
#print axioms labels_eq
#print axioms packet_eq_of_off_location
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
