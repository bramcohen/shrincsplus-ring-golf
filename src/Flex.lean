import MorePairs
namespace Short2755.Primary.Flex
open Windows Coverage Credit
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
def ratio : ℚ := 45/100
def available (w : Row) : ℚ := match w.cap with
  | 1024 => 284686/10^7
  | 611382492 => 285225/10^7
  | 2056437386 => 286562/10^7
  | 5333738689 => 289928/10^7
  | 12148001999 => 297452/10^7
  | 23265933138 => 307859/10^7
  | 39128479546 => 323456/10^7
  | 55336026449 => 340356/10^7
  | 71761947897 => 358539/10^7
  | _ => 0
def active (w : Row) := available w * (part true w).m
def inactive := Shared.inactive
def t (w : Row) : Inputs := { Shared.t w with
  m := max ((part false w).m + ratio * (part true w).m)
    (base - d .equal + (active w + inactive w)) }
def shift (w : Row) := (t w).m-base+d .equal
def budget (w : Row) := active w + inactive w
def checks (w : Row) : Prop :=
  (t w).m < base ∧ budget w ≤ shift w ∧ 2*shift w ≤ 4*d .equal ∧
  budget w + ((t w).m^2/10^6 + shift w ^ 2)/(4*d .equal) + (t w).u + (t w).f ≤
    cost (Shared.t w) .equal
theorem caps (w : Row) (hw : w ∈ tightTable) : checks w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold checks <;> decide +kernel

def payAll := Shared.payAll
def pad (w : Row) (r : Raw) := Joint.pad r (t w)
structure Bounds (w : Row) (r : Raw) : Prop where
  mean : (r.norm 0).m ≤ (part false w).m + ratio*(part true w).m
  high : (r.norm 0).u ≤ (t w).u
  fire : (r.norm 0).f ≤ (t w).f
  heavy : 0 ≤ (r.norm 0).h ∧ (r.norm 0).h ≤ (r.norm 0).m
  lower : (r.norm 0).h ≤ payAll r
  combined : payAll r ≤ budget w

def Ready (w : Row) (x : Raw) : Prop :=
    let r := pad w x
    x.muLo ≤ r.muLo ∧ acc*r.muLo < Alt131.c ∧ r.heavyM ≤ r.muLo ∧ 0 < D .equal ∧
    0 ≤ delta r .equal ∧ 2*delta r .equal+acc*r.heavyM ≤ 4*D .equal ∧
    total r .equal ≤ Alt131.c+cost (Shared.t w) .equal/2^127

theorem ready {w : Row} (hw : w ∈ tightTable) {x : Raw} (h : Bounds w x) :
    Ready w x := by
  let r := pad w x
  have ha : 0 < acc := by decide +kernel
  have hd := (repricing .equal).1
  have he : acc*r.muLo*2^127 = (t w).m := by
    simp only [r,pad,Joint.pad]
    field_simp
  have hm : (x.norm 0).m ≤ (t w).m := by
    exact h.mean.trans (le_max_left _ _)
  obtain ⟨hlt,hs,hj,hc⟩ := caps w hw
  have hz := h.heavy.1
  have hn := sub_nonneg.mpr (((h.lower.trans h.combined).trans hs))
  have hh := h.heavy.2.trans hm
  have hs2 := pow_le_pow_left₀ hn (sub_le_self _ hz) 2
  have eq : delta r .equal = (shift w - (x.norm 0).h)/2^127 := by
    unfold delta shift base D
    rw [← he]
    change acc*(r.muLo-r.heavyM)-Alt131.c+_ = (_ - acc*r.heavyM*2^127)/_
    ring
  have hp : total r .equal = Alt131.c+
      (payAll x+((t w).m^2/10^6+(shift w-(x.norm 0).h)^2)/(4*d .equal)+
      (x.norm 0).u+(x.norm 0).f)/2^127 := by
    unfold total payAll Shared.payAll
    rw [eq,← he]
    simp only [r,pad,Joint.pad,Raw.norm,D]
    field_simp
    ring
  rw [← he] at hm hh
  simp only [Raw.norm] at hm hh
  refine ⟨le_of_mul_le_mul_left (le_of_mul_le_mul_right hm (by positivity)) ha,
    lt_of_mul_lt_mul_right (he.trans_lt hlt) (by positivity),
    le_of_mul_le_mul_left (le_of_mul_le_mul_right hh (by positivity)) ha,
    by unfold D; positivity,?_,?_,?_⟩
  · rw [eq]; positivity
  · rw [eq]
    change 2*((shift w - acc*r.heavyM*2^127)/2^127)+acc*r.heavyM ≤ _
    have hx : 0 ≤ acc*r.heavyM*2^127 := hz
    unfold D
    linarith only [hj,hx]
  · rw [hp]
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact le_trans (add_le_add (add_le_add (add_le_add h.combined
      (div_le_div_of_nonneg_right (add_le_add_right hs2 _) (by positivity))) h.high) h.fire) hc

theorem close (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (raw : Row → Raw) (inputs : ∀ w ∈ tightTable, Bounds w (raw w))
    (rates : ∀ w (_hw : w ∈ tightTable), w.lo ≤ q → q ≤ w.hi →
      Ready w (raw w) → ∀ data, momentsOK data w →
      ∃ t e : ℚ, p ≤ allowance * combined131 q t e ∧
        t ≤ tier*(q*tape131 .equal w)+2/2^160 ∧ e ≤ q*early131 w) :
    p ≤ q * (limit .equal/2^127) := by
  obtain ⟨w,hw,hl,hh⟩ := tightCovered q low high
  obtain ⟨data,hd⟩ := moments131 w hw
  obtain ⟨t,e,h,ht,he⟩ := rates w hw hl hh (ready hw (inputs w hw)) data hd
  have ok := checked .equal w hw
  obtain ⟨_,_,_,_,_,_,_,_,_,hb⟩ := ok
  refine h.trans ?_
  calc
    _ ≤ allowance * (q * bill131 .equal w) :=
      mul_le_mul_of_nonneg_left (compose131 (checked .equal w hw) hl ht he) (by unfold allowance; positivity)
    _ = q * (allowance * bill131 .equal w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)


def left (w : Row) := active w - MorePairs.charge w/(4*d .equal)
theorem gain (w : Row) (hw : w ∈ tightTable) :
    (2818/100000)*(part true w).m ≤ left w ∧
    (w.cap = 71761947897 → (3544/100000)*(part true w).m ≤ left w) := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
#print axioms gain
#print axioms caps
#print axioms close
end Short2755.Primary.Flex
