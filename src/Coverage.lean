import Windows93

namespace Short2755.Coverage
open Windows
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 100000

/-- Units of 2^-127. The light part of path is l/(4*d), so that changing
d includes repricing the light term. A separately rounded light price
must fit this bound at the chosen d. -/
structure Inputs where
  m : ℚ
  h : ℚ
  u : ℚ
  f : ℚ
  v : ℚ
  l : ℚ

def C : ℚ := c*2^127
def budget (w : Row) : ℚ := w.excess*2^127
def gap (x : Inputs) := C-x.m+x.h
def noise (x : Inputs) := x.v+x.m^2/10^6+x.l
def remQ (x : Inputs) (b : ℚ) := b-x.h-x.u-x.f
def opt (x : Inputs) (b : ℚ) := gap x+2*remQ x b
def shift (x : Inputs) (d : ℚ) := x.m-x.h-C+d
def charge (x : Inputs) (d : ℚ) :=
  C+(noise x+shift x d ^ 2)/(4*d)+x.h+x.u+x.f

theorem witness (x : Inputs) (b : ℚ) (hm : x.m < C) (hh : 0 ≤ x.h)
    (hr : 0 ≤ remQ x b) (hv : noise x ≤ 4*remQ x b*(gap x+remQ x b)) :
    ∃ d : ℚ, d = opt x b ∧ 0 < d ∧ 0 ≤ shift x d ∧ 2*shift x d+x.h ≤ 4*d ∧
      charge x d ≤ C+b := by
    have hd : 0 < opt x b := by unfold opt gap; linarith
    refine ⟨opt x b, rfl, hd, ?_, ?_, ?_⟩
    · unfold shift opt gap; linarith
    · unfold shift opt gap; linarith
    · have h : (noise x+shift x (opt x b)^2)/(4*opt x b) ≤ remQ x b := by
        rw [div_le_iff₀ (by positivity)]
        unfold shift opt gap at *
        linarith only [hv]
      unfold charge
      unfold remQ at h
      linarith only [h]

/-- Sharp feasibility test, including the centering side conditions. -/
theorem sharp (x : Inputs) (b : ℚ) (hm : x.m < C) (hh : 0 ≤ x.h)
    (hr : 0 ≤ remQ x b) :
    noise x ≤ 4*remQ x b*(gap x+remQ x b) ↔
    ∃ d : ℚ, 0 < d ∧ 0 ≤ shift x d ∧ 2*shift x d+x.h ≤ 4*d ∧
      charge x d ≤ C+b := by
  constructor
  · intro hv
    obtain ⟨d,_,h⟩ := witness x b hm hh hr hv
    exact ⟨d,h⟩
  · rintro ⟨d, hd, _, _, h⟩
    have h' : (noise x+shift x d ^ 2)/(4*d) ≤ remQ x b := by
      unfold charge at h
      unfold remQ
      linarith only [h]
    rw [div_le_iff₀ (by positivity)] at h'
    have hs := sq_nonneg (d-opt x b)
    unfold opt at hs
    unfold shift at h'
    unfold gap at *
    linarith only [hs,h']

def Fits (x t : Inputs) : Prop :=
  0 ≤ x.h ∧ x.h ≤ x.m ∧ x.m ≤ t.m ∧ x.h ≤ t.h ∧ x.u ≤ t.u ∧
  x.f ≤ t.f ∧ x.v ≤ t.v ∧ x.l ≤ t.l

def Valid (t : Inputs) (b : ℚ) : Prop :=
  t.m < C ∧ 0 ≤ t.h ∧ 0 ≤ remQ t b ∧ noise t ≤ 4*remQ t b*(gap t+remQ t b)

theorem fit (x t : Inputs) (b : ℚ) (h : Fits x t) (ht : Valid t b) :
    x.m < C ∧ x.h ≤ x.m ∧ ∃ d : ℚ, d = opt x b ∧ 0 < d ∧ 0 ≤ shift x d ∧
    2*shift x d+x.h ≤ 4*d ∧ charge x d ≤ C+b := by
  obtain ⟨h0,h1,hm,hh,hu,hf,hv,hl⟩ := h
  obtain ⟨hm',hh',hr,hn⟩ := ht
  have hr' : remQ t b ≤ remQ x b := by unfold remQ; linarith
  have hg : gap t+remQ t b ≤ gap x+remQ x b := by unfold gap remQ; linarith
  have h0' : 0 ≤ x.m := h0.trans h1
  have hg' : 0 ≤ gap t+remQ t b := by unfold gap; linarith
  refine ⟨hm.trans_lt hm', h1, witness x b (hm.trans_lt hm') h0 (hr.trans hr') ?_⟩
  calc noise x ≤ noise t := by unfold noise; gcongr
       _ ≤ _ := hn
       _ ≤ _ := by gcongr; linarith

def limits (m h u f v l : ℚ) : Inputs :=
  ⟨m/10^12,h/10^12,u/10^12,f/10^12,v/10^12,l/10^12⟩

def target (w : Row) : Inputs :=
  match w.cap with
  | 1024 => limits 596765015965 2503732098 2725255584 100000000 6772738906 5154039726 -- G, 0.205604746
  | 611382492 => limits 599141877040 2512433082 2753338446 100000000 6801029977 5170662429 -- H, 0.205359782
  | 2056437386 => limits 604793871236 2533783393 2820777703 100000000 6870158696 5211534791 -- I, 0.20483713
  | 5333738689 => limits 617791355283 2586040925 2979401936 100000000 7038095128 5311943192 -- J, 0.203913626
  | 12148001999 => limits 645627892561 2708923240 3335838379 100000000 7429724605 5549052675 -- K, 0.202845371
  | 23265933138 => limits 693486251465 2930932424 4002582830 100000000 8139698799 5977157624 -- L, 0.201821082
  | 39128479546 => limits 767320594286 3190535803 5167522078 118000000 9017854553 6465955596 -- M, 0.195130874
  | 55336026449 => limits 850014022347 3130604892 6672925076 194000000 9006262476 6304709956 -- N, 0.169829188
  | 71761947897 => limits 941929510520 2245961663 8600523895 346000000 6576120354 4494882556 -- O, 0.108034281
  | _ => limits 0 0 0 0 0 0

theorem valid (w : Row) (hw : w ∈ table) : Valid (target w) (budget w) := by
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold Valid <;> decide +kernel

theorem all (w : Row) (hw : w ∈ table) (x : Inputs) (hx : Fits x (target w)) :
    x.m < C ∧ x.h ≤ x.m ∧ ∃ d : ℚ, d = opt x (budget w) ∧ 0 < d ∧ 0 ≤ shift x d ∧
    2*shift x d+x.h ≤ 4*d ∧ charge x d ≤ C+budget w :=
  fit x _ _ hx (valid w hw)
#print axioms all
end Short2755.Coverage
