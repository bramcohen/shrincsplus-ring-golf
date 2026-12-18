import Weights
namespace Short2755.Primary
open Credit Windows Coverage
set_option exponentiation.threshold 100000
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

def amount (w : Row) (heavy : Bool) (discount : Bool) : ℚ :=
  let ns : List ℕ := (weights w).zipWith (fun v r =>
    (if heavy then v.2 else v.1) * (if discount then r.2.2 else 10^12)) direct
  (ns.sum : ℚ) / 10^24

def inflated (w : Row) (heavy : Bool) :=
  (if heavy then (248/100 : ℚ) else 231/100) * amount w heavy true

theorem allows (w : Row) (hw : w ∈ tightTable) :
    (weights w).length = 18 ∧ amount w false false = (part true w).m ∧
    amount w true false = (part true w).h ∧
    0 ≤ inflated w false ∧ inflated w false ≤ one .single * (part true w).m ∧
    0 ≤ inflated w true ∧ inflated w true ≤ one .single * (part true w).h ∧
    0 ≤ (part true w).v ∧ 0 ≤ (part true w).l := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

-- This is a sufficient aggregate transfer condition. It includes repair,
-- changed entry law, any excess outside the selected loads and classification.
structure Transfer (w : Row) where
  r : Raw
  l : ℚ
  heavy : 0 ≤ (r.norm l).h ∧ (r.norm l).h ≤ (r.norm l).m
  mean : (r.norm l).m ≤ (part false w).m + inflated w false
  heavyBound : (r.norm l).h ≤ (part false w).h + inflated w true
  off : (r.norm l).v ≤ (part false w).v + (part true w).v
  lightBound : l ≤ (part false w).l + (part true w).l
  high : (r.norm l).u ≤ (target .single w).u
  fire : (r.norm l).f ≤ (target .single w).f
  path : acc*r.path (D .single)*2^127 ≤ acc*r.heavyM*2^127+light .single*l

private def directCover {p o a t r : ℚ} (h : p ≤ o+r) (hp : 0 ≤ r) (hr : r ≤ t*a) :
    Cover p o a t :=
  ⟨[],r,hp,by simpa using h,by simpa using hr⟩

def fromTransfer {w : Row} (hw : w ∈ tightTable) (i : Transfer w) : Evidence .single w where
  r := i.r
  l := i.l
  heavy := i.heavy
  high := i.high
  fire := i.fire
  path := i.path
  meanPay := by
    obtain ⟨_,_,_,a,b,_⟩ := allows w hw
    exact directCover i.mean a b
  heavyPay := by
    obtain ⟨_,_,_,_,_,a,b,_⟩ := allows w hw
    exact directCover i.heavyBound a b
  offPay := by
    obtain ⟨_,_,_,_,_,_,_,a,_⟩ := allows w hw
    exact directCover i.off a (by simp [two])
  lightPay := by
    obtain ⟨_,_,_,_,_,_,_,_,a⟩ := allows w hw
    exact directCover i.lightBound a (by simp [two])

theorem singleBound (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (inputs : ∀ w ∈ tightTable, Transfer w)
    (rates : ∀ w (hw : w ∈ tightTable), w.lo ≤ q → q ≤ w.hi →
      Conditions .single w (fromTransfer hw (inputs w hw)) → ∀ data, momentsOK data w →
      ∃ t e : ℚ, p ≤ allowance * combined131 q t e ∧
        t ≤ tier*(q*tape131 .single w)+2/2^160 ∧ e ≤ q*early131 w) :
    p ≤ q * ((999818/10^6)/2^127) :=
  close .single q low high p (fun w hw => fromTransfer hw (inputs w hw)) rates
#print axioms rounded
#print axioms allows
#print axioms singleBound
end Short2755.Primary
