import Uniform2754CarrierTargets
import Uniform2754HighLoadCarrierRolled
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000


/-! Exact reduction to load slices. A certificate for load h never has to
check the step inequality at a census of load greater than h. -/
namespace Coins.Account.CarrierProjection
open Rolling CarrierRolled CarrierPaid

def slice (h : ℕ) : Finset Census :=
  ((((range (h+1)) ×ˢ range (h+1)) ×ˢ (range (h+1) ×ˢ range (h+1))).image
    fun x => (⟨x.1.1,x.1.2,x.2.1,x.2.2,h-(x.1.1+x.1.2+x.2.1+x.2.2)⟩ : Census)).filter
    fun z => z.load=h

theorem mem_slice {h : ℕ} {z : Census} : z ∈ slice h ↔ z.load=h := by
  refine ⟨fun m => (mem_filter.mp m).2,fun e => mem_filter.mpr ⟨?_,e⟩⟩
  obtain ⟨k,a,b,c,d⟩ := z
  simp only [Census.load] at e
  refine mem_image.mpr ⟨((k,a),(b,c)),?_,?_⟩
  · simp only [mem_product,mem_range]
    omega
  · simp [Census.mk.injEq]
    omega

def projected (T : Table) (h : ℕ) : ℚ :=
  ∑ z ∈ slice h, T z / (z.centers.factorial : ℚ)

theorem zero_table : table8 0 0 = 0 := by
  have no (d : ℕ) : terminalPrice8 d 0 0 = 0 := by
    simp [terminalPrice8,grade8,Reentry.Partial.merged,Reentry.Partial.invoice]
  simp [table8,mix8,back8,no]

theorem zero_terminal (z : Census) (hz : z.load = 0) : endTable z = 0 := by
  obtain ⟨k,a,b,c,d⟩ := z
  simp only [Census.load] at hz
  have ek : k = 0 := by omega
  have eb : b = 0 := by omega
  simp [endTable,endTariff,ek,eb,zero_table]

theorem zero_rolled (L : ℕ → Rolling.Step) (k d : ℕ) (hd : 36-d ≤ k)
    (z : Census) (hz : z.load = 0) : rolled L d z = 0 := by
  induction k generalizing d z with
  | zero =>
    rw [rolled,dif_pos (by omega)]
    exact zero_terminal _ hz
  | succ k ih =>
    by_cases endDay : 36 ≤ d
    · rw [rolled,dif_pos endDay]
      exact zero_terminal _ hz
    rw [rolledStep L (by omega),Rolling.roll]
    apply sum_eq_zero
    intro p hp
    by_cases e : p.load = 0
    · rw [ih (d+4) (by omega) p e,zero_mul]
    rw [Rolling.entryZero _ hp z (by omega),mul_zero]

theorem zero_projection (L : ℕ → Rolling.Step) (d : ℕ) :
    projected (rolled L d) 0 = 0 := by
  apply sum_eq_zero
  intro z hz
  rw [zero_rolled L _ d le_rfl z (mem_slice.mp hz),zero_div]

structure Certificate (L : ℕ → Rolling.Step) (T : ℕ → Table) (s h : ℕ) : Prop where
  seed : ∀ z, z.load ≤ h → endTable z ≤ T 36 z
  step : ∀ d, s ≤ d → d < 36 → d % 4 = 0 →
    ∀ z, z.load ≤ h → Rolling.roll (L d) (T (d+4)) z ≤ T d z

variable {L : ℕ → Rolling.Step} {T : ℕ → Table} {s h : ℕ}

theorem Certificate.dominates (c : Certificate L T s h)
    (k d : ℕ) (lo : s ≤ d) (date : d + 4*k = 36) (z : Census) (hz : z.load ≤ h) :
    rolled L d z ≤ T d z := by
  induction k generalizing d z with
  | zero =>
    have e : d = 36 := by omega
    rw [e,rolledEnd]
    exact c.seed _ hz
  | succ k ih =>
    rw [rolledStep L (by omega)]
    refine le_trans ?_ (c.step d lo (by omega) (by omega) z hz)
    exact rollMono _ _ (fun p _ hp => ih (d+4) (by omega) (by omega) p (hp.trans hz))

theorem Certificate.bound (c : Certificate L T s h) (hi : s ≤ 36) (al : s%4=0)
    {v : ℚ} (last : projected (T s) h ≤ v) :
    projected (rolled L s) h ≤ v := by
  refine le_trans ?_ last
  refine sum_le_sum fun z hz => div_le_div_of_nonneg_right ?_ (by positivity)
  exact c.dominates ((36-s)/4) s le_rfl (by omega) z (mem_slice.mp hz).le

theorem Certificate.pay (c : Certificate L T s h) (k b : ℕ) (hk : k+b ≤ h) :
    table8 k b ≤ (b.factorial : ℚ) * T 36 (Rolling.terminal k b) := by
  refine (rolledPay L k b).trans ?_
  rw [rolledEnd]
  exact mul_le_mul_of_nonneg_left (c.seed _ (by simpa [Rolling.terminal,Census.load] using hk))
    (by positivity)


open _root_.Uniform2754.CarrierTargets (rows checked valid)

/-- Exact statement for a single row of dyadic targets. -/
def Fits (L : ℕ → Rolling.Step) (d : ℕ) (values : List ℕ) :=
  ∀ h, h < values.length →
    projected (rolled L d) h ≤ (values[h]?.getD 0 : ℕ) / (2:ℚ)^107

theorem target_zero (L : ℕ → Rolling.Step) {t d : ℕ} {v : List ℕ}
    (row : (t,d,v) ∈ _root_.Uniform2754.CarrierTargets.rows) :
    projected (rolled L d) 0 = (v[0]?.getD 0 : ℕ) / (2:ℚ)^107 := by
  have h := _root_.Uniform2754.CarrierTargets.checked
  unfold _root_.Uniform2754.CarrierTargets.valid at h
  simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  have hv : v.head? = some 0 := (h.2 _ row).1.1.1.2
  rw [zero_projection]
  cases v <;> simp at hv ⊢
  simp [hv]

/-- Only positive loads need explicit numeric certificates. -/
theorem fits_of_positive (L : ℕ → Rolling.Step) {t d : ℕ} {v : List ℕ}
    (row : (t,d,v) ∈ _root_.Uniform2754.CarrierTargets.rows)
    (pos : ∀ h, 0 < h → h < v.length →
      projected (rolled L d) h ≤ (v[h]?.getD 0 : ℕ) / (2:ℚ)^107) : Fits L d v := by
  intro h he
  by_cases e : h = 0
  · subst h; exact (target_zero L row).le
  exact pos h (by omega) he

#print axioms fits_of_positive

#print axioms zero_projection
#print axioms Certificate.bound
#print axioms Certificate.pay
end Coins.Account.CarrierProjection
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
