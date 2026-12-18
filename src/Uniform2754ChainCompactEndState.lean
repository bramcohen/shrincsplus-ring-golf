import Uniform2754ChainCompactEndQuote
import Uniform2754ChainCompactEndRows
import Uniform2754ChainCompactMixState
namespace Uniform2754.ChainCompact.End
open Mix Uniform2754.Small
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000
set_option exponentiation.threshold 100000

def origin : State := ⟨2,0,0,2,0⟩

structure Data where
  source : Prices
  dest : Prices
  blob : ℕ → ℕ → ℕ
  tail : ℕ → ℕ

def code (b : Prices) (s : State) (high : Bool) := b.tags (page b.cap s high)
def tagAt (b : Prices) (s : State) (high : Bool) := code b s high % 2^52
def shapeAt (b : Prices) (s : State) (high : Bool) := b.shape s.k (slot (tagAt b s high))
def atEnd (b : Prices) (s : State) (high : Bool) := value 20 (shapeAt b s high) (tagAt b s high)
def alive (b : Prices) (s : State) (high : Bool) :=
  decide (used s ≤ b.cap ∧ 2^52 ≤ code b s high)

def material (b : Prices) (s : State) (t l : ℕ) (high : Bool) (o : Outcome) : Cell.Entry :=
  let z := Mix.next s t l o
  ⟨t+l,1,o.raw,tagAt b z high,shapeAt b z high⟩

def outcomes (p : Data) (role m : ℕ) := cells (2+m) (p.blob role m)
def entries (p : Data) (t l r : ℕ) (hi : Bool) :=
  (outcomes p r (t+l)).map (material p.dest origin t l hi)

abbrev Eval := List Cell.Entry → ℕ

/-- The profile maximum is applied to complete endpoint contractions. -/
def direct (p : Data) (ev : Eval) (t l : ℕ) (hi : Bool) :=
  let val := fun r => ev (entries p t l r hi)
  if l=1 then spike (val 1) (val 2) (val 5) (val 6)
  else 4*4^l*val 0

def synthetic (p : Data) (ev : Eval) (hi : Bool) := 4*ev (entries p 1 0 1 hi)

def scalar (p : Data) (t l : ℕ) :=
  ((outcomes p 0 (t+l)).map (spill p.tail 17 origin t l)).sum

def charges (p : Data) (ev : Eval) (l t : ℕ) :=
  let z := rowScale (t+l)
  if 4 < t+l then z * 4 * 4^l * F * scalar p t l
  else z * 100^17 * line (6-(t+l)) (2-l) (direct p ev t l false) (direct p ev t l true)

def special (p : Data) (ev : Eval) :=
  rowScale 1 * 100^17 * line 5 2 (synthetic p ev false) (synthetic p ev true)

def A := F * common
def S : ℕ := 2^244

def ev (i : ℕ) : Eval := fun es => Cell.total es i

def bundle (p : Data) (hi : Bool) : Bool :=
  (List.range 66).all fun i =>
    let run := fun es => fast es i
    End.test 4 2 A hi (charges p run) (special p run) (atEnd p.source origin hi i)

theorem bundle_read (p : Data) (high : Bool) (ok : bundle p high = true) (i : ℕ) (hi : i < 66) :
    End.test 4 2 A high (charges p (ev i)) (special p (ev i)) (atEnd p.source origin high i) = true := by
  have e : ev i = (fun es => fast es i) := funext fun es => (fast_eq es i hi).symm
  rw [e]
  exact List.all_eq_true.mp ok i (List.mem_range.mpr hi)

def target (p : Data) (i w : ℕ) :=
  blend 4 w ((atEnd p.source origin false i:ℚ)/S) ((atEnd p.source origin true i:ℚ)/S)

theorem all_older (p : Data) (lo : bundle p false = true) (up : bundle p true = true)
    (i w : ℕ) (hi : i < 66) (hw : w ≤ 4) :
    quote 4 2 6 1 (single (A*S) (charges p (ev i)) (special p (ev i)))
      (unitPrice (A*S) (charges p (ev i))) (fun _ => 0) w ≤ target p i w :=
  interpolate 4 2 A S 6 w _ _ _ _ (by decide) hw (by decide) (by decide)
    (bundle_read p false lo i hi) (bundle_read p true up i hi)

theorem successor (p : Data) (t l r : ℕ) (o : Outcome)
    (hb : p.dest.cap = 8) (hl : l ≤ 2) (ht : t ≤ 4) (h : o ∈ outcomes p r (t+l)) :
    endWidth p.dest.cap (Mix.next origin t l o) = 6-(t+l) ∧ 2-l ≤ 6-(t+l) := by
  have le := ((member _ _ _).mp h).1
  rw [hb]
  simp only [endWidth,used,Mix.next,origin]
  omega

def valid (p : Data) (t l r : ℕ) : Bool :=
  let checkAt := fun high =>
    checkList (entries p t l r high) &&
    (outcomes p r (t+l)).all (fun o => alive p.dest (Mix.next origin t l o) high)
  (decide (2-l = 6-(t+l)) || checkAt false) && (decide (2-l = 0) || checkAt true)

def verify (p : Data) : Bool :=
  decide (p.source.cap = 8 ∧ p.dest.cap = 8) &&
  alive p.source origin false && alive p.source origin true && valid p 1 0 1 &&
  (List.range 5).all (fun t => valid p t 0 0) &&
  (List.range 4).all (fun t => [1,2,5,6].all (fun r => valid p t 1 r)) &&
  (List.range 3).all (fun t => valid p t 2 0)

#print axioms all_older
#print axioms successor
end Uniform2754.ChainCompact.End
