import Uniform2754SmallPanel
import Uniform2754SmallVector
import Uniform2754ChainCompactFullBounds
namespace Uniform2754.Small.Panel
open ChainCompact ChainCompact.Full
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 200000

def ok (a b : Price) :=
  decide (a.limit < 2^1535 ∧ b.limit < 2^1535) && Small.Vector.fits a.value b.value

theorem le {x y : Price} {f g : ℕ → ℕ} (hf : Carries x f) (hg : Carries y g)
    (h : ok x y = true) (i : ℕ) (hi : i < 66) : f i ≤ g i := by
  simp only [ok,Bool.and_eq_true] at h
  obtain ⟨a,b⟩ := h
  have c := of_decide_eq_true a
  rw [hf.1,hg.1] at b
  exact Small.Vector.sound f g (fun j hj => (hf.2 j hj).trans_lt c.1)
    (fun j hj => (hg.2 j hj).trans_lt c.2) b i hi

abbrev Engine := ℕ → ℕ → Bool → Bool → ℕ
def Good (v : Engine) (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State) :=
  ∀ t l boost high, s.k+t+l ≤ 8 → t+l ≤ 4 →
    v t l boost high = word (fun i => Batch.amount blob p q u b s i t l boost high)

def localBill (v : Engine) (q u b : ℕ) (s : Mix.State) (t l : ℕ) (boost : Bool) :=
  let w := if b<2 ∨ b=10 then 0 else Page.cap q-s.k-s.x-s.y-(t+l)
  let a := fun high => Price.mk (v t l boost high) (2^488)
  scale ((32768*N u b)^(4-(t+l))*100^27) (mix w (s.h-l) (a false) (a true))

def detail (v : Engine) (q u b : ℕ) (s : Mix.State) (l t : ℕ) :=
  if detailed q b s t l then localBill v q u b s t l false else flat 0

def first (v : Engine) (q u b : ℕ) (s : Mix.State) :=
  if s.k+(1+0)>8 then flat 0 else if detailed q b s 1 0 then localBill v q u b s 1 0 false
  else flat (4^0*Full.fee q u b s.k (1+0) (2*(s.x+s.y)+s.h-0))

def boostBill (v : Engine) (q u b : ℕ) (s : Mix.State) :=
  if detailed q b s 1 0 then localBill v q u b s 1 0 true else scale 2 (first v q u b s)

def target (p : Page.Store) (q b : ℕ) (s : Mix.State) (high : Bool) : Price :=
  ⟨End.assemble 1536 (Page.lane p q b s high) 66,2^293⟩

variable {v : Engine} {blob : Blob} {p : Page.Store} {q u b : ℕ} {s : Mix.State}

theorem localEq (h : Good v blob p q u b s) (t l : ℕ) (boost : Bool)
    (e : detailed q b s t l) :
    Carries (localBill v q u b s t l boost) (fun i => Batch.localPrice blob p q u b s i t l boost) := by
  have hk : s.k+t+l ≤ 8 := by rw [Nat.add_assoc]; exact e.1
  have a (high : Bool) : Carries ⟨v t l boost high,2^488⟩
      (fun i => Batch.amount blob p q u b s i t l boost high) :=
    ⟨h _ _ _ _ hk e.2.1,fun i hi => (Full.Vector.amount_lt blob p q u b s t l boost high hk e.2.1 i hi).le⟩
  exact times _ (blend _ _ (a false) (a true))

theorem detailEq (h : Good v blob p q u b s) (l t : ℕ) :
    Carries (detail v q u b s l t) (fun i => Clip.detail blob p q u b s i l t) := by
  unfold detail Clip.detail
  split_ifs with e
  · exact localEq h _ _ _ e
  · exact constant 0

theorem firstEq (h : Good v blob p q u b s) :
    Carries (first v q u b s) (fun i => Batch.P blob p q u b s i 0 1) := by
  unfold first Batch.P
  split_ifs with e a
  · exact constant 0
  · exact localEq h _ _ _ a
  · exact constant (4^0*Full.fee q u b s.k (1+0) (2*(s.x+s.y)+s.h-0))

theorem boostEq (h : Good v blob p q u b s) :
    Carries (boostBill v q u b s) (fun i => Batch.W blob p q u b s i) := by
  unfold boostBill Batch.W
  split_ifs with e
  · exact localEq h _ _ _ e
  · exact times _ (firstEq h)

theorem targetEq (p : Page.Store) (q b : ℕ) (s : Mix.State) (high : Bool) :
    Carries (target p q b s high) (Page.lane p q b s high) :=
  ⟨End.assemble_eq ..,fun _ _ => (value_lt _ _ _ _ (by decide)).le⟩


def check (v : Engine) (p : Page.Store) (q u b : ℕ) (s : Mix.State) (high : Bool) :=
  let c := ChainDetailed.rates q u b (Full.A u b s.k) s
  let w := if high then Page.span q b s else 0
  let fixed := flat (Clip.scalar c q u b s w)
  let varying := weigh c w (min 4 (8-s.k)) (detail v q u b s)
  let d := c.d^c.N
  ok (plus (plus fixed varying) (scale (d*w) (boostBill v q u b s)))
    (scale d (plus (scale c.A (target p q b s high)) (scale (2*w) (first v q u b s))))

theorem paid (h : Good v blob p q u b s) (high : Bool)
    (hc : check v p q u b s high = true) (i : ℕ) (hi : i<66) :
    Full.accepts blob p q u b s i high = true := by
  let c := ChainDetailed.rates q u b (Full.A u b s.k) s
  let w := if high then Page.span q b s else 0
  have a := constant (Clip.scalar c q u b s w)
  have e := weighed c w (min 4 (8-s.k)) (f:=Clip.detail blob p q u b s) (detailEq h)
  have left := add (add a e) (times (c.d^c.N*w) (boostEq h))
  have right := times (c.d^c.N) (add (times c.A (targetEq p q b s high)) (times (2*w) (firstEq h)))
  rw [←Clip.equivalent _ _ _ _ _ _ _ _ hi]
  exact decide_eq_true (le left right hc i hi)
#print axioms paid
end Uniform2754.Small.Panel
