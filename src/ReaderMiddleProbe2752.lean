import ReaderMenuChoice2752
import ReaderPath2752

/-! ReaderMiddleProbe2752 §§1–3. Erased indices can be a proper subset of physical slots. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Account
open Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu (Label exact_limits)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open ShrincsGolf (Sizes)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option exponentiation.threshold 550

variable {sz : Sizes} {D V : Type}

theorem middle_selected (u : Request sz V) (hit : u.M.Hit u.hid u.es u.ring) :
    ∃ j, selected u.M u.hid u.es u.ring = some (j,u.M.val j) ∧ u.hid u.es j := by
  unfold MData.Hit at hit
  cases e : u.M.kind u.ring <;> rw [e] at hit
  · obtain ⟨j,hj,hidden,eq⟩ := hit
    exact ⟨j,by simp [selected,e,hj,eq],hidden⟩
  · rcases hit with ⟨left,eq⟩ | ⟨left,right,eq⟩
    · exact ⟨u.M.sel u.ring false,by simp [selected,e,left,eq],left.1⟩
    · exact ⟨u.M.sel u.ring true,by simp [selected,e,left,right,eq],right.1⟩
  · exact False.elim hit

namespace Request

def asks (a : D ↪ V) (u : Request sz V) (p : D × Label) : Prop :=
  u.probe = some (a p.1,p.2)

theorem asks_unique {a : D ↪ V} {u : Request sz V} {p q : D × Label}
    (hp : asks a u p) (hq : asks a u q) : p = q := by
  unfold asks at hp hq
  have eq := Option.some.inj (hp.symm.trans hq)
  exact Prod.ext (a.injective (Prod.mk.inj eq).1) (Prod.mk.inj eq).2

def projected (a : D ↪ V) (u : Request sz V) : Option (D × Label) :=
  if h : ∃ p, asks a u p then some h.choose else none

theorem projected_iff (a : D ↪ V) (u : Request sz V) (p : D × Label) :
    projected a u = some p ↔ asks a u p := by
  unfold projected
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun eq => eq ▸ h.choose_spec,asks_unique h.choose_spec⟩
  next h => exact iff_of_false (by simp) (fun hp => h ⟨p,hp⟩)

def exposes (u : Request sz V) : Prop :=
  u.active ∧ ∃ j v, selected u.M u.hid u.es u.ring = some (j,v) ∧ u.hid u.es j

def succeeds (u : Request sz V) : Prop := u.active ∧ u.M.Hit u.hid u.es u.ring

theorem projected_exposes (a : D ↪ V) (u : Request sz V)
    (h : projected a u ≠ none) : u.exposes := by
  obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨on,sel,hid⟩ := (u.probe_iff _).mp ((projected_iff a u p).mp hp)
  exact ⟨on,_,_,sel,hid⟩

variable [Fintype D] [DecidableEq D] (a : D ↪ V) (E : D → Finset Label)
    (req : (D → Label) → Request sz V)

theorem projected_stable
    (prefixes : ∀ x ∈ box E, ∀ j, (req x).active → (req x).hid (req x).es (a j) →
      ∀ y ∈ box E, (∀ k, k ≠ j → x k = y k) → (req x).Same (req y)) :
    Probe.StableAt E (fun x => projected a (req x)) := by
  intro x hx j b hp y hy he
  have ask := (projected_iff a (req x) (j,b)).mp hp
  have facts := ((req x).probe_iff (a j,b)).mp ask
  exact (projected_iff a (req y) (j,b)).mpr
    (transport _ _ (prefixes x hx j facts.1 facts.2.2 y hy he) (a j,b) ask)

omit [Fintype D] [DecidableEq D] in
theorem projected_wins (x : D → Label)
    (slots : ∀ j v, selected (req x).M (req x).hid (req x).es (req x).ring = some (j,v) →
      (req x).hid (req x).es j → ∃ i, a i = j)
    (val : ∀ j, (req x).M.val (a j) = encode (x j))
    (h : (req x).succeeds) : Probe.wins (fun y => projected a (req y)) x := by
  obtain ⟨j,sel,hid⟩ := middle_selected (req x) h.2
  obtain ⟨i,rfl⟩ := slots j _ sel hid
  rw [val] at sel
  exact ⟨i,(projected_iff a (req x) (i,x i)).mpr
    (((req x).probe_iff (a i,x i)).mpr ⟨h.1,sel,hid⟩)⟩

open Finset
/-- One step of the middle transfer, charging the selected hidden request
even when the operand fails to encode a label or misses the hidden value. -/
theorem projected_average (small : ∀ i, (E i).card ≤ 24)
    (slots : ∀ x ∈ box E, ∀ j v,
      selected (req x).M (req x).hid (req x).es (req x).ring = some (j,v) →
      (req x).hid (req x).es j → ∃ i, a i = j)
    (val : ∀ x ∈ box E, ∀ j, (req x).M.val (a j) = encode (x j))
    (prefixes : ∀ x ∈ box E, ∀ j, (req x).active → (req x).hid (req x).es (a j) →
      ∀ y ∈ box E, (∀ k, k ≠ j → x k = y k) → (req x).Same (req y)) :
    (∑ x ∈ (box E).filter (fun x => (req x).succeeds), Probe.weight E x) ≤
      (∑ x ∈ (box E).filter (fun x => (req x).exposes), Probe.weight E x) * Probe.ceiling := by
  have hc : 0 ≤ Probe.ceiling :=
    div_nonneg exact_limits.1 (sub_pos.mpr exact_limits.2.1).le
  have avg := Probe.partial_average E _ small (projected_stable a E req prefixes)
  refine le_trans ?_ (avg.trans (mul_le_mul_of_nonneg_right ?_ hc))
  · apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => Probe.positive E small x)
    intro x hx
    obtain ⟨hx,hit⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,projected_wins a req x (slots x hx) (val x hx) hit⟩
  · apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => Probe.positive E small x)
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,projected_exposes a (req x) hp⟩

#print axioms projected_average
end Request
end
end Uniform2754.Compiler.Tape.ReaderService.Account

namespace Uniform2754.Compiler.Tape.ReaderService.Account
open Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu (Label exact_limits)
open Uniform2754.Menu.Transport
open ShrincsGolf (Sizes)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option exponentiation.threshold 550

/-- One projected context. Its physical and erased index types may differ. -/
structure MiddleBox (sz : Sizes) (D V : Type) [Fintype D] [DecidableEq D] where
  a : D ↪ V
  E : D → Finset Label
  req : (D → Label) → Request sz V
  small : ∀ i, (E i).card ≤ 24
  slots : ∀ x ∈ box E, ∀ j v,
    selected (req x).M (req x).hid (req x).es (req x).ring = some (j,v) →
    (req x).hid (req x).es j → ∃ i, a i = j
  val : ∀ x ∈ box E, ∀ j, (req x).M.val (a j) = encode (x j)
  prefixes : ∀ x ∈ box E, ∀ j, (req x).active → (req x).hid (req x).es (a j) →
    ∀ y ∈ box E, (∀ k, k ≠ j → x k = y k) → (req x).Same (req y)

/-- Sum the local estimate using only the two marginal comparisons. -/
theorem projected_eM {sz : Sizes} {Ω A S C : Type}
    [Fintype Ω] [Fintype A] [Fintype S] [Fintype C]
    (M Z : Ω → A → S → ℚ) {D V : C → Type} [∀ c, Fintype (D c)] [∀ c, DecidableEq (D c)]
    (B : ∀ c, MiddleBox sz (D c) (V c))
    (scale : C → ℚ) (nonneg : ∀ c, 0 ≤ scale c)
    (cover : (∑ ω, ∑ a, ∑ s, M ω a s) ≤ ∑ c, scale c *
      ∑ x ∈ (box (B c).E).filter (fun x => ((B c).req x).succeeds), Probe.weight (B c).E x)
    (charge : (∑ c, scale c *
      ∑ x ∈ (box (B c).E).filter (fun x => ((B c).req x).exposes), Probe.weight (B c).E x)
      ≤ ∑ ω, ∑ a, ∑ s, Z ω a s) :
    (∑ ω, ∑ a, ∑ s, M ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s := by
  have hc : 0 ≤ Probe.ceiling :=
    div_nonneg exact_limits.1 (sub_pos.mpr exact_limits.2.1).le
  rw [show readerGamma = Probe.ceiling from rfl, mul_comm Probe.ceiling]
  refine cover.trans (le_trans ?_ (mul_le_mul_of_nonneg_right charge hc))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro c _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Request.projected_average (B c).a (B c).E
    (B c).req (B c).small (B c).slots (B c).val (B c).prefixes) (nonneg c)

#print axioms projected_eM
end
end Uniform2754.Compiler.Tape.ReaderService.Account
