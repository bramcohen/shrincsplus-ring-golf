import AltSurv
import Revised
namespace Short2755.Primary.RateAudit
open Windows Coverage Credit Finset
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 100000

theorem taylor {y : ℚ} (lo : 0 ≤ y) (hi : y ≤ 1) :
    (l6 y : ℝ) ≤ Real.exp (-(y:ℝ)) := by
  have b := AltSurv.exp_neg_ge (y:=(y:ℝ)) (by exact_mod_cast lo) (by exact_mod_cast hi) (n:=6) (by decide)
  apply le_trans (le_of_eq ?_) b
  unfold l6
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem survival {w : Row} (ok : OK .equal w) {q : ℕ} (lo : w.lo ≤ q) :
    floorQ*q + (1-(1-hazard131 .equal w)^q) ≤ q*tape131 .equal w := by
  obtain ⟨hw,_,_,a,b,c,_⟩ := ok
  have hy : 0 ≤ y131 .equal w := by unfold y131; positivity
  have hl := taylor hy c
  unfold y131 at hl
  push_cast at hl
  have hh := AltSurv.surv_window (b:=(hazard131 .equal w:ℝ))
    (by exact_mod_cast a) (by simpa using (Rat.cast_le (K := ℝ)).mpr b) hw lo hl
  unfold tape131
  rw [mul_add,mul_comm floorQ]
  apply add_le_add le_rfl
  unfold y131
  exact_mod_cast hh

structure Law (ι : Type) [Fintype ι] where
  wt : ι → ℚ
  pos : ∀ i, 0 ≤ wt i
  unit : ∑ i, wt i = 1

variable {ι : Type} [Fintype ι]

def Law.ev (μ : Law ι) (f : ι → ℚ) := ∑ i, μ.wt i * f i

theorem Law.affine (μ : Law ι) (f g : ι → ℚ) (a b : ℚ)
    (h : ∀ i, f i ≤ a+b*g i) : μ.ev f ≤ a+b*μ.ev g := by
  have z := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.pos i))
  simp only [mul_add,sum_add_distrib,← sum_mul,μ.unit,one_mul] at z
  exact z.trans_eq (by unfold Law.ev; rw [mul_sum]; congr 1; apply sum_congr rfl; intros; ring)

structure Tape (ι : Type) [Fintype ι] extends Law ι where
  mx : ι → ℚ
  low : ∀ i, floorQ ≤ mx i
  hi : ∀ i, mx i ≤ 1

def Tape.cost (t : Tape ι) (q : ℕ) :=
  t.ev (fun i => floorQ*q+(1-(1-(t.mx i-floorQ))^q))

theorem tangent (x b : ℚ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (q : ℕ) :
    (1-b)^q+q*(1-b)^(q-1)*b ≤ (1-x)^q+q*(1-b)^(q-1)*x := by
  exact_mod_cast AltSurv.pow_tangent_one (h:=(x:ℝ)) (b:=(b:ℝ))
    (by exact_mod_cast hx) (by exact_mod_cast hx') (by exact_mod_cast hb) (by exact_mod_cast hb') q

theorem Tape.strong (t : Tape ι) {w : Row} (ok : OK .equal w)
    {q : ℕ} (lo : w.lo ≤ q) {raw : Raw} (ready : Flex.Ready w raw)
    (h : t.ev t.mx ≤ total (Flex.pad w raw) .equal) : t.cost q ≤ q*tape131 .equal w := by
  let b := hazard131 .equal w
  have hb : 0 ≤ b := ok.2.2.2.1
  have hb' : b ≤ 1 := (ok.2.2.2.2.1).trans (by norm_num)
  have bound : t.ev t.mx ≤ b+floorQ := by
    apply h.trans
    unfold b hazard131
    rw [sub_add_cancel]
    exact ready.2.2.2.2.2.2
  let slope : ℚ := q*(1-b)^(q-1)
  have hs : 0 ≤ slope := mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hb') _)
  apply le_trans _ (survival ok lo)
  apply le_trans (t.toLaw.affine _ t.mx (floorQ*q + (1-(1-b)^q)-slope*(b+floorQ)) slope ?_)
  · change _ ≤ floorQ*q + (1-(1-b)^q)
    linarith only [mul_le_mul_of_nonneg_left bound hs]
  intro i
  have fp : 0 ≤ floorQ := by unfold floorQ; positivity
  have z := tangent (t.mx i-floorQ) b (sub_nonneg.mpr (t.low i))
    ((sub_le_self _ fp).trans (t.hi i)) hb hb' q
  unfold slope
  linarith only [z]

theorem early {w : Row} (ok : OK .equal w) {q : ℕ} (lo : w.lo ≤ q) (hi : q ≤ w.hi)
    {m : ℚ} (nn : 0 ≤ m) (hm : m ≤ w.second) :
    1/2^367 + (w.theta*(q*s + q*s*(q*s)) + (1/w.theta)*m) ≤ q*early131 w := by
  have hp : 0 < (w.lo : ℚ) := by exact_mod_cast ok.1
  have hl : (w.lo : ℚ) ≤ q := by exact_mod_cast lo
  have hh : (q : ℚ) ≤ w.hi := by exact_mod_cast hi
  have ht := ok.2.2.2.2.2.2.1
  have hs : 0 ≤ s := by unfold s; positivity
  have hw := nn.trans hm
  have c : w.second/w.theta + 1/2^367 ≤ q*((w.second/w.theta + 1/2^367)/w.lo) := by
    rw [mul_div_assoc',le_div_iff₀ hp,mul_comm (w.second/w.theta + _)]
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  have u := mul_le_mul_of_nonneg_left hh (show 0 ≤ w.theta*q*s^2 by positivity)
  have v := div_le_div_of_nonneg_right hm ht.le
  unfold early131
  rw [mul_add (q:ℚ)]
  rw [show (1/w.theta)*m = m/w.theta by ring]
  linarith only [c,u,v]
#print axioms Tape.strong
#print axioms early
end Short2755.Primary.RateAudit

namespace Short2755.Primary.RateAudit
open Windows Coverage Credit Finset
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 100000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Tape.weak (t : Tape ι) (q : ℕ) :
    t.cost q ≤ q * t.ev t.mx := by
  have z := t.toLaw.affine (fun i => floorQ*q+(1-(1-(t.mx i-floorQ))^q)) t.mx 0 q
  rw [zero_add] at z
  apply z
  intro i
  have fp : 0 ≤ floorQ := by unfold floorQ; positivity
  have h := tangent (t.mx i-floorQ) 0 (sub_nonneg.mpr (t.low i))
    ((sub_le_self _ fp).trans (t.hi i)) le_rfl (by norm_num) q
  simp only [sub_zero,one_pow] at h
  linarith only [h]

theorem Tape.coarse (t : Tape ι) {q : ℕ} (hq : q ≤ 2^127) : t.cost q ≤ 2 := by
  have z := t.toLaw.affine (fun i => floorQ*q+(1-(1-(t.mx i-floorQ))^q)) t.mx 2 0
  simp only [zero_mul,add_zero] at z
  apply z
  intro i
  have fp : 0 ≤ floorQ := by unfold floorQ; positivity
  have h : floorQ*q ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (show (q:ℚ) ≤ 2^127 by exact_mod_cast hq) fp).trans
    unfold floorQ
    norm_num
  have b : 0 ≤ 1-(t.mx i-floorQ) := by linarith [t.hi i]
  linarith only [h,pow_nonneg b q]

structure Keys (κ ι : Type) [Fintype κ] [Fintype ι] extends Law κ where
  tape : κ → Tape ι
  weak : κ → ℚ
  dead : κ → ℚ
  weakNN : ∀ k, 0 ≤ weak k
  deadNN : ∀ k, 0 ≤ dead k
  weakTail : toLaw.ev weak ≤ 1/2^24
  deadTail : toLaw.ev dead ≤ 1/2^160

def Keys.applies (K : Keys κ ι) (w : Row) (r : Raw) :=
  ∀ k, (K.tape k).ev (K.tape k).mx ≤ total (Flex.pad w r) .equal ∨
    (1 ≤ K.weak k ∧ (K.tape k).ev (K.tape k).mx ≤ 3*Alt131.c) ∨ 1 ≤ K.dead k

theorem Keys.bound (K : Keys κ ι) {w : Row} (ok : OK .equal w)
    {q : ℕ} (lo : w.lo ≤ q) (hi : q ≤ w.hi)
    {r : Raw} (ready : Flex.Ready w r) (covers : K.applies w r) :
    K.ev (fun k => (K.tape k).cost q) ≤ tier*(q*tape131 .equal w)+2/2^160 := by
  let x := (q:ℚ)*tape131 .equal w
  have hw : 3*Alt131.c ≤ 5*tape131 .equal w := ok.2.2.2.2.2.2.2.2.1
  have hp : 0 ≤ tape131 .equal w := by
    have : 0 ≤ Alt131.c := by decide +kernel
    linarith only [hw,this]
  have xp : 0 ≤ x := by unfold x; positivity
  have h (k : κ) : (K.tape k).cost q ≤ x + 5*x*K.weak k + 2*K.dead k := by
    have a := K.weakNN k
    have b := K.deadNN k
    rcases covers k with h|⟨hwk,h⟩|h
    · exact ((K.tape k).strong ok lo ready h).trans
        ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    · have z : (K.tape k).cost q ≤ 5*x := ((K.tape k).weak q).trans
        ((mul_le_mul_of_nonneg_left (h.trans hw) (Nat.cast_nonneg q)).trans_eq (by unfold x; ring))
      linarith only [b,xp,z,mul_le_mul_of_nonneg_left hwk xp]
    · have z := (K.tape k).coarse (hi.trans ok.2.2.1)
      linarith only [h,xp,z,mul_nonneg xp a]
  have z := sum_le_sum (s:=univ) (fun k _ => mul_le_mul_of_nonneg_left (h k) (K.pos k))
  have eq (f : κ → ℚ) (a : ℚ) :
      ∑ i, K.wt i * (a * f i) = a * K.ev f := by
    unfold Law.ev; rw [mul_sum]; apply sum_congr rfl; intros; ring
  simp only [mul_add,sum_add_distrib,eq,← sum_mul,K.unit,one_mul] at z
  apply z.trans
  change x + 5*x*K.ev K.weak + 2*K.ev K.dead ≤ tier*x + 2/2^160
  unfold tier
  linarith only [mul_le_mul_of_nonneg_left K.weakTail xp,K.deadTail]

#print axioms Keys.bound
end Short2755.Primary.RateAudit

namespace Short2755.Primary.RateAudit
open Windows Coverage Credit Finset
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 100000
def tail (q : ℕ) (w : Row) : ℚ :=
  let v : ℚ := 1/2^w.k
  (1+s*v)^q / (1+v)^(w.cap+1)

theorem expSmall : Real.exp (-255) ≤ 1/2^367 := by
  have e : (2717 / 1000 : ℝ) ≤ Real.exp 1 := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg zero_le_one 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [Real.exp_neg,one_div]
  apply inv_anti₀ (by positivity)
  calc
    (2:ℝ)^367 ≤ (2717 / 1000 : ℝ)^255 := by norm_num
    _ ≤ (Real.exp 1)^255 := pow_le_pow_left₀ (by norm_num) e _
    _ = Real.exp 255 := by rw [← Real.exp_nat_mul]; norm_num

theorem tailBound {w : Row} (ok : OK .equal w) {q : ℕ} (hi : q ≤ w.hi) :
    tail q w ≤ 1/2^367 := by
  let v : ℚ := 1/2^w.k
  have vp : 0 ≤ v := by unfold v; positivity
  have sp : 0 ≤ s := by unfold s; positivity
  have hu : (q:ℚ)*(s*v) - (w.cap+1 : ℕ)*(v/(1+v)) ≤ -255 := by
    have ht := ok.2.2.2.2.2.2.2.1
    rw [← mul_assoc]
    exact (sub_le_sub (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show (q:ℚ) ≤ w.hi by exact_mod_cast hi) sp) vp) le_rfl).trans ht
  have hv : 0 ≤ (v : ℝ) := by exact_mod_cast vp
  have hs : 0 ≤ (s : ℝ) := by exact_mod_cast sp
  have u1 : (1+(s:ℝ)*v)^q ≤ Real.exp (q*((s:ℝ)*v)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp ((s:ℝ)*v)) _
  have u2 : Real.exp (((w.cap+1 : ℕ) : ℝ)*(v/(1+(v:ℝ)))) ≤ (1+(v:ℝ))^(w.cap+1) := by
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    rw [← Real.le_log_iff_exp_le (by positivity)]
    have a := Real.one_sub_inv_le_log_of_pos (show 0 < 1+(v:ℝ) by positivity)
    exact le_trans (by field_simp; linarith) a
  suffices z : (tail q w : ℝ) ≤ (1:ℝ)/2^367 by
    exact (Rat.cast_le (K:=ℝ)).mp (by simpa using z)
  apply le_trans _ expSmall
  have hreal : (q:ℝ)*(s*v:ℚ) - ((w.cap+1:ℕ):ℝ)*(v/(1+v):ℚ) ≤ -255 := by exact_mod_cast hu
  refine le_trans ?_ (Real.exp_le_exp.mpr hreal)
  rw [Real.exp_sub]
  change (((1+s*v)^q/(1+v)^(w.cap+1):ℚ):ℝ) ≤ _
  push_cast
  exact div_le_div₀ (Real.exp_pos _).le u1 (Real.exp_pos _) (by simpa using u2)

def unsigned (q : ℕ) (w : Row) (m : ℚ) :=
  tail q w + (w.theta*(q*s + q*s*(q*s)) + (1/w.theta)*m)

def Evidence (q : ℕ) (p : ℚ) (w : Row) (r : Raw) : Prop :=
  ∃ (n l : ℕ) (K : Keys (Fin n) (Fin l)) (m : ℚ) (y : ℕ) (f : ℕ → Fin 5 → ℚ),
    K.applies w r ∧ 0 ≤ m ∧ m ≤ w.second ∧
    (∀ u z, 0 ≤ f u z) ∧ p ≤ Alt131.Bucket.cells y f ∧
    Alt131.Bucket.rectangle f ≤ combined131 q (K.ev (fun k => (K.tape k).cost q)) (unsigned q w m)

theorem derive {w : Row} (ok : OK .equal w) {q : ℕ} (lo : w.lo ≤ q) (hi : q ≤ w.hi)
    {r : Raw} (ready : Flex.Ready w r) {p : ℚ} (h : Evidence q p w r) :
    ∃ t e : ℚ, p ≤ allowance * combined131 q t e ∧
      t ≤ tier*(q*tape131 .equal w)+2/2^160 ∧ e ≤ q*early131 w := by
  obtain ⟨_,_,K,m,y,f,covers,nn,hm,hf,hp,hb⟩ := h
  refine ⟨_,_,viaRectangle y f hf hp hb,K.bound ok lo hi ready covers,?_⟩
  exact (add_le_add (tailBound ok hi) le_rfl).trans (early ok lo hi nn hm)

theorem close (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (raw : Row → Raw) (inputs : ∀ w ∈ tightTable, Flex.Bounds w (raw w))
    (rates : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi → Evidence q p w (raw w)) :
    p ≤ q * (Flex.tighter/2^127) := by
  apply Flex.closeTighter q low high p raw inputs
  intro w hw lo hi ready _ _
  exact derive (checked .equal w hw) lo hi ready (rates w hw lo hi)

#print axioms tailBound
#print axioms derive
#print axioms close
end Short2755.Primary.RateAudit
