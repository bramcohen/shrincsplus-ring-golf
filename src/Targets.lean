import Reserve
import Alt131

namespace Short2755.Primary
open Windows Coverage Credit
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000

theorem same : Alt131.acc = acc ∧ Alt131.A = 131 ∧ Alt131.K_MSG = 4002 ∧
    Alt131.T_MSG = 108098 ∧ Alt131.Z = Z := by decide +kernel

inductive Mode where
  | equal | mixed | single
def d : Mode → ℚ | .equal => Joint.d | .mixed => 84/100 | .single => 93/100
def D (m : Mode) := d m/2^127
def one : Mode → ℚ | .equal => 1/2 | .mixed => 1/4 | .single => 1/12
def two : Mode → ℚ | .equal => 1/2 | .mixed => 3/4 | .single => 1
def light : Mode → ℚ
  | .equal => 1
  | .mixed => 2260691857/2741284764
  | .single => 1020957613/1370642382
def kap (m : Mode) (i : ℕ) : ℕ :=
  match m with
  | .equal => Joint.kap i
  | .mixed => [3767819761,2260691857,1356415114].getD i 0
  | .single => [3403192042,2041915226,1225149136].getD i 0

theorem repricing (m : Mode) : 0 < d m ∧ 0 < light m ∧ ∀ i < 3,
    Joint.cost i ≤ kap m i/2^8 * (4*D m) ∧
    ((kap m i - 1 : ℕ) : ℚ)/2^8 * (4*D m) < Joint.cost i ∧
    (kap m i : ℚ) ≤ light m * Joint.kap i := by cases m <;> decide +kernel

def base := Alt131.c * 2^127
def target (m : Mode) (w : Row) : Inputs :=
  let a := part true w
  let b := part false w
  let h := b.h + one m*a.h
  let z := Assessment.ceiling true w
  ⟨max (b.m + one m*a.m) (base-d m+h),h,z.u,z.f,
    b.v+two m*a.v,light m*(b.l+two m*a.l)⟩

def gap (x : Inputs) (m : Mode) := x.m-x.h-base+d m
def cost (x : Inputs) (m : Mode) :=
  (x.v+x.m^2/10^6+gap x m ^ 2)/(4*d m) + x.h+x.l+x.u+x.f
def valid (m : Mode) (w : Row) : Prop :=
  let t := target m w
  0 ≤ t.h ∧ t.h ≤ t.m ∧ t.m < base ∧ 0 ≤ gap t m ∧ 2*gap t m+t.h ≤ 4*d m

theorem validAll (m : Mode) (w : Row) (hw : w ∈ tightTable) : valid m w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases m <;> unfold valid <;> decide +kernel

structure Evidence (m : Mode) (w : Row) where
  r : Raw
  l : ℚ
  heavy : 0 ≤ (r.norm l).h ∧ (r.norm l).h ≤ (r.norm l).m
  high : (r.norm l).u ≤ (target m w).u
  fire : (r.norm l).f ≤ (target m w).f
  meanPay : Cover (r.norm l).m (part false w).m (part true w).m (one m)
  heavyPay : Cover (r.norm l).h (part false w).h (part true w).h (one m)
  offPay : Cover (r.norm l).v (part false w).v (part true w).v (two m)
  lightPay : Cover l (part false w).l (part true w).l (two m)
  path : acc*r.path (D m)*2^127 ≤ acc*r.heavyM*2^127+light m*l

def padded {m : Mode} {w : Row} (i : Evidence m w) := Joint.pad i.r (target m w)
def delta (r : Raw) (m : Mode) := acc*(r.muLo-r.heavyM)-Alt131.c+D m
def total (r : Raw) (m : Mode) :=
  Alt131.c+(acc^2*(r.off+r.muLo^2/10^6)+delta r m^2)/(4*D m)+acc*r.path (D m)+acc*r.muHi+r.fire

theorem filled (m : Mode) (w : Row) (hw : w ∈ tightTable) (x : Inputs)
    (hf : Fits x (target m w)) (he : x.m = (target m w).m) :
    x.m < base ∧ x.h ≤ x.m ∧ 0 ≤ gap x m ∧ 2*gap x m+x.h ≤ 4*d m ∧
    cost x m ≤ cost (target m w) m := by
  obtain ⟨hz,hx,_,hh,hu,hf,hv,hl⟩ := hf
  obtain ⟨_,_,hm,hs,_⟩ := validAll m w hw
  have hd := (repricing m).1
  have hm' := he.trans_lt hm
  refine ⟨hm',hx,?_,?_,?_⟩
  · unfold gap at *
    linarith only [he,hh,hs]
  · unfold gap
    linarith only [hm',hz,hd]
  have hs' : gap x m ^ 2 - gap (target m w) m ^ 2 ≤ ((target m w).h-x.h)*(4*d m) := by
    have hp : 0 ≤ 4*d m-gap x m-gap (target m w) m := by
      unfold gap
      linarith only [hm',hm,hz,hh,hd]
    have eq : gap x m-gap (target m w) m = (target m w).h-x.h := by unfold gap; rw [he]; ring
    have h := mul_nonneg (sub_nonneg.mpr hh) hp
    rw [← eq] at h ⊢
    linarith only [h]
  unfold cost
  rw [he]
  apply add_le_add _ hf
  apply add_le_add _ hu
  apply add_le_add _ hl
  field_simp
  linarith only [hs',hv]

theorem priced {m : Mode} {w : Row} (hw : w ∈ tightTable) (i : Evidence m w) :
    let r := padded i
    i.r.muLo ≤ r.muLo ∧ acc*r.muLo < Alt131.c ∧ r.heavyM ≤ r.muLo ∧ 0 < D m ∧
    0 ≤ delta r m ∧ 2*delta r m+acc*r.heavyM ≤ 4*D m ∧
    total r m ≤ Alt131.c+cost (target m w) m/2^127 := by
  intro r
  have ha : 0 < acc := by decide +kernel
  have hd := (repricing m).1
  have he : (r.norm (light m*i.l)).m = (target m w).m := by
    simp only [r,padded,Joint.pad,Raw.norm]
    field_simp
  have hm : (i.r.norm i.l).m ≤ (target m w).m := (pay i.meanPay).trans (le_max_left _ _)
  have hle : i.r.muLo ≤ r.muLo := by
    rw [← he] at hm
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_right hm (by positivity)) ha
  have fit : Fits (r.norm (light m*i.l)) (target m w) :=
    ⟨i.heavy.1,(i.heavy.2.trans hm).trans he.ge,he.le,pay i.heavyPay,i.high,i.fire,
      pay i.offPay,mul_le_mul_of_nonneg_left (pay i.lightPay) (repricing m).2.1.le⟩
  obtain ⟨hm',hh,hs,hj,hb⟩ := filled m w hw _ fit he
  simp only [Raw.norm,base,gap] at hm' hh hs hj
  refine ⟨hle,?_,?_,by unfold D; positivity,?_,?_,?_⟩
  · exact lt_of_mul_lt_mul_right hm' (by positivity)
  · exact le_of_mul_le_mul_left (le_of_mul_le_mul_right hh (by positivity)) ha
  · unfold delta D; linarith only [hs]
  · unfold delta D; linarith only [hj]
  · have hp : acc*r.path (D m)*2^127 ≤ acc*r.heavyM*2^127+light m*i.l := i.path
    generalize cost (target m w) m = b at hb ⊢
    simp only [Raw.norm,cost,gap,base] at hb
    unfold total delta D
    unfold D at hp
    field_simp at hb ⊢
    linarith only [hb,mul_le_mul_of_nonneg_right hp hd.le]
#print axioms priced
end Short2755.Primary
