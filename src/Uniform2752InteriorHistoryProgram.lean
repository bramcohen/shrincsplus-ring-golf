import Uniform2752InteriorHistoryTrace
import Uniform2752InteriorBandPhysicalProgram
import Uniform2752InteriorBandPhysicalStep

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

/-! Initial and terminal obligations for the layer-free trace. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
section

open Bands.Boundary Uniform2752InteriorBandTargets

def start (n : Fin 29) : State := (0,0,n,false)

def initial (u q : ℕ) (s : State) : ℚ :=
  if s = start s.2.2.1 then (binomial u q s.2.2.1.val : ℚ) else 0

def terminal (G : ℕ → ℕ → ℚ) (s : State) : ℚ :=
  if goodEnd s then G s.2.1.val s.2.2.1.val * 2^200 else 0

def program (u q : ℕ) (G : ℕ → ℕ → ℚ) (w : ℕ → State → State → ℚ) : Program State :=
  ⟨w, mark, terminal G, initial u q, fun s => s.2.2.1.val⟩

theorem initial_mass (u q c : ℕ) (hc : c ≤ 28) :
    (∑ s : State with s.2.2.1.val = c, initial u q s) = (binomial u q c : ℚ) := by
  let n : Fin 29 := ⟨c, by omega⟩
  rw [sum_eq_single_of_mem (start n) (mem_filter.mpr ⟨mem_univ _, rfl⟩)]
  · simp [initial,start,n]
  · intro s hs ne
    have eq : s.2.2.1 = n := Fin.ext (mem_filter.mp hs).2
    unfold initial
    rw [if_neg (fun e => ne (e.trans (congrArg start eq)))]

theorem terminal_bound (G : ℕ → ℕ → ℚ) (pos : 0 ≤ G 0 0) (s : State) :
    (addr 11 s).change = 0 ∧ ((addr 11 s).flag = 0 ∨ (addr 11 s).flag = 4) ∧
      (addr 11 s).count ≤ 12 ∧ terminal G s ≤ G (addr 11 s).flag (addr 11 s).count * 2^200 := by
  by_cases h : goodEnd s
  · simp only [addr,h,not_true_eq_false,and_false,if_false,terminal,if_true]
    exact ⟨h.1,h.2.1,h.2.2.1,le_rfl⟩
  · unfold addr terminal
    rw [if_pos (And.intro rfl h), if_neg h]
    exact ⟨rfl,Or.inl rfl,by decide,mul_nonneg pos (by positivity)⟩

theorem program_checked {u q : ℕ} {G : ℕ → ℕ → ℚ} {w : ℕ → State → State → ℚ}
    {p : Inputs} {phys : PhysicalRow} {H : ℕ → ℕ → ℕ → ℚ}
    (h : Ends u q p G) (hq : q ≤ 28) (pos : 0 ≤ G 0 0)
    (fit : EntryFit p.den p.blocks phys) (mix : MixFit p.front p.blocks H)
    (w0 : ∀ b s x, b < 11 → 0 ≤ w b s x)
    (dates : ∀ b, b < 11 → ∀ s, PhysicalDate phys H p (program u q G w) addr b s) :
    (program u q G w).Checked p State (continuation p addr false) (continuation p addr true) := by
  refine physical_program h hq fit mix _ addr w0 ?_ dates (terminal_bound G pos) ?_
    (initial_mass u q) ?_
  · intro s
    change 0 ≤ initial u q s
    unfold initial
    split <;> positivity
  · intro s nz
    change initial u q s ≠ 0 at nz
    change s.2.2.1.val ≤ q
    by_contra! gt
    simp [initial,binomial,Nat.choose_eq_zero_of_lt gt] at nz
  · intro s nz
    change initial u q s ≠ 0 at nz
    have eq : s = start s.2.2.1 := by
      by_contra bad
      simp [initial,bad] at nz
    generalize s.2.2.1 = i at eq
    subst s
    simp [addr,program,start]

#print axioms initial_mass
#print axioms terminal_bound
#print axioms program_checked
end

/-! One handoff multiplier for a whole trace, independent of how many
local alternatives lead to the same successor. -/
section

open InteriorFoldRecur Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch

variable {X : Type} (g : Program X) (i : Fin 11) (r : ℚ)

def scaled : Program X :=
  { g with w := fun b s x => g.w b s x / (if b = i.val then r else 1) }

theorem path_scaled (s : X) (p : Fin 11 → X) :
    pathW (scaled g i r).w 0 s p = pathW g.w 0 s p / r := by
  unfold pathW
  simp only [scaled, Nat.zero_add, Finset.prod_div_distrib]
  have e : (∏ j : Fin 11, if j.val = i.val then r else 1) = r := by
    rw [prod_eq_single_of_mem i (mem_univ _)]
    · exact if_pos rfl
    · exact fun j _ ne => if_neg (fun h => ne (Fin.ext h))
  rw [e]

theorem charge_scaled (u : Program.Trace X 11) :
    (scaled g i r).charge u = g.charge u / r := by
  unfold Program.charge
  rw [path_scaled]
  simp only [scaled]
  ring

theorem mixture_scaled (ds : List Change) (rate : ℕ → ℚ) (w : Change → X → ℚ) (x : X) :
    mixture ds (fun d => rate d / r) w x = mixture ds rate w x / r := by
  induction ds with
  | nil => simp [mixture]
  | cons d ds ih =>
    simp only [mixture,List.map_cons,List.sum_cons] at *
    rw [ih]
    ring

variable {k : Fin 3} {q : ℕ} {F : Family k q} {c : Case} {p : Inputs}
    {v e : ℕ → State → ℚ} {f : Kernel}

theorem scaled_exact (a : Program State) (hr : 0 < r)
    (hm : a.mark = mark) (full : FullPayment F c a)
    (len : p.blocks.length = 11)
    (checked : (scaled a i r).Checked p State v e) :
    avg (fun b => avg (F.toPaths.sched selected c b)) ≤ r * (p.exactValue / ((16 * 2^k.val : ℚ)^q * 2^200)) := by
  have summed := (scaled a i r).fiber_bound (F.toPaths.members selected c)
    (trace c) (fun x => fee F x / r) (by
      intro u
      rw [← sum_div, charge_scaled]
      exact div_le_div_of_nonneg_right (marked_payment F c a hm full u) hr.le)
  have bound := checked.exact_bound
  rw [len] at bound
  have h := summed.trans bound
  simp only [fee, ← sum_div, ← sum_mul] at h
  rw [PathsAt.average, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  rw [mul_comm r]
  exact (div_le_iff₀ hr).mp h

theorem scaled_bound (a : Program State) (hr : 0 < r)
    (hm : a.mark = mark) (full : FullPayment F c a)
    (len : p.blocks.length = 11)
    (checked : (scaled a i r).Checked p State v e)
    (recur : RecurTarget p.den p.front p.T0 p.T4 p.blocks p.initial)
    (ev : p.roundedValue = some (f k q c (previous k q c))) :
    avg (fun b => avg (F.toPaths.sched selected c b)) ≤ r * kernelCost f k q c := by
  refine (scaled_exact i r a hr hm full len checked).trans ?_
  unfold kernelCost
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (p.rounded recur ev) (by positivity)) hr.le

#print axioms path_scaled
#print axioms charge_scaled
#print axioms mixture_scaled
#print axioms scaled_exact
#print axioms scaled_bound
end

/-! Scale only the first block. The constituent physical steps retain
their exact continuation and side fees. -/
section

open Bands.Boundary Uniform2752InteriorBandTargets Uniform2752InteriorBandValue

variable {X : Type} [Fintype X] {p : Inputs} {phys : PhysicalRow}
    {H : ℕ → ℕ → ℕ → ℚ} {a : ℕ → X → Address} {g : Program X}
    {i : Fin 11} {r : ℚ} {s : X}

theorem scaled_inactive (b : ℕ) (dead : ∀ x, g.w b s x = 0) :
    PhysicalDate phys H p (scaled g i r) a b s :=
  .inactive (fun x => by simp [scaled,dead x])

theorem scaled_other {b : ℕ} (ne : b ≠ i.val) (date : PhysicalDate phys H p g a b s) :
    PhysicalDate phys H p (scaled g i r) a b s := by
  have eq : (scaled g i r).w b s = g.w b s := by funext x; simp [scaled,ne]
  cases date with
  | inactive dead => exact scaled_inactive b dead
  | ordinary ad atB nd hf ord un src plain step up =>
    exact .ordinary ad atB nd hf ord un src plain step (by rw [eq]; exact up)
  | first ad atB nd hf fst hc r0 cap steps up =>
    exact .first ad atB nd hf fst hc r0 cap steps (by rw [eq]; exact up)

theorem scaled_first {B : BlockIn} {fi : FlagIn} {c : ℕ}
    {rate : ℕ → ℚ} {w : Change → X → ℚ} (pos : 0 < r)
    (ad : a i.val s = ⟨0,fi.f,c⟩)
    (atB : p.blocks[10-i.val]? = some B) (nd : (B.flags.map FlagIn.f).Nodup)
    (hf : fi ∈ B.flags) (fst : B.first = true) (hc : c ≤ 28)
    (r0 : ∀ d ∈ alternatives p i.val fi, 0 ≤ rate d.1)
    (cap : ∀ d, rate d ≤ r * H fi.f (index i.val c) d)
    (steps : ∀ d op W, ChangeSource (p.stateAt (i.val+1)).1 (p.stateAt (i.val+1)).2 fi d op W →
      Nonempty (PhysicalStep phys p a i.val c fi op W (w (d,qadvance op W fi.f)) (g.mark i.val s)))
    (up : ∀ x, g.w i.val s x ≤ scale i.val c * mixture (alternatives p i.val fi) rate w x) :
    PhysicalDate phys H p (scaled g i r) a i.val s := by
  refine .first (rate := fun d => rate d / r) (w := w) ad atB nd hf fst hc
    (fun d hd => div_nonneg (r0 d hd) pos.le) ?_ steps ?_
  · intro d
    rw [div_le_iff₀ pos,mul_comm]
    exact cap d
  · intro x
    rw [mixture_scaled, ← mul_div_assoc]
    simpa only [scaled,if_pos rfl] using div_le_div_of_nonneg_right (up x) pos.le

#print axioms scaled_inactive
#print axioms scaled_other
#print axioms scaled_first
end

/-! Pool uncompressed incoming counts after multiplying each
successor by its own scale ratio. The same pool pays either side
and their sum. -/
section

open Bands.Boundary Uniform2752InteriorBandTargets Uniform2752InteriorBandValue

def counts (b c : ℕ) := (range 29).filter fun n => index b n = c

def pool (row : PhysicalRow) : PhysicalRow := fun b f d c j m =>
  ⟨∑ n ∈ counts b c, (row b f d n j m).left, ∑ n ∈ counts b c, (row b f d n j m).right⟩

def pooled (S : Finset ℕ) (u : ℕ → Allowance) : Allowance :=
  ⟨∑ n ∈ S, (u n).left, ∑ n ∈ S, (u n).right, ∑ n ∈ S, (u n).tail⟩

variable {row : PhysicalRow} {b f d c j : ℕ} {m : Bool}

theorem pool_contains (hc : c ≤ 28)
    (pos : ∀ n ∈ counts b (index b c),
      0 ≤ (row b f d n j m).left ∧ 0 ≤ (row b f d n j m).right) :
    (row b f d c j m).Below (pool row b f d (index b c) j m) := by
  have mem : c ∈ counts b (index b c) := mem_filter.mpr ⟨mem_range.mpr (by omega),rfl⟩
  exact ⟨single_le_sum (fun n hn => (pos n hn).1) mem,
    single_le_sum (fun n hn => (pos n hn).2) mem⟩

theorem pool_fits (u : ℕ → Allowance)
    (paid : ∀ n ∈ counts b c, Fits (row b f d n j m) (u n)) :
    Fits (pool row b f d c j m) (pooled (counts b c) u) := by
  constructor
  · simpa only [sum_add_distrib] using sum_le_sum (fun n hn => (paid n hn).left)
  · simpa only [sum_add_distrib] using sum_le_sum (fun n hn => (paid n hn).right)
  · simpa only [sum_add_distrib] using sum_le_sum (fun n hn => (paid n hn).total)

variable {X : Type} [Fintype X] {phys : PhysicalRow}
    {p : Inputs} {a : ℕ → X → Address} {fi : FlagIn} {op : Op} {W : QFlags}

theorem side_ratio (side : X → Bool) (w : X → ℚ) (mark : X → Prop) (t : Bool) :
    sideCost a b side (fun x => w x / scale b c) mark j m t =
      ∑ x with bucket a b x = j ∧ decide (mark x) = m ∧ side x = t,
        w x * (scale (b+1) (a (b+1) x).count / scale b c) := by
  unfold sideCost
  exact sum_congr rfl fun x _ => by ring

def poolStep (hc : c ≤ 28) (stored : (d,op) ∈ (0,fi.plain)::fi.locals)
    (side : X → Bool) (w : X → ℚ) (mark : X → Prop) (nn : ∀ x, 0 ≤ w x)
    (pos : ∀ j m, ∀ n ∈ counts b (index b c),
      0 ≤ (row b fi.f d n j m).left ∧ 0 ≤ (row b fi.f d n j m).right)
    (bound : ∀ j m, (sidePair a b side (fun x => w x / scale b c) mark j m).Below
      (row b fi.f d c j m))
    (link : ∀ x, w x ≠ 0 → p.flagsAt (b+1) (a (b+1) x).change = W ∧
      (a (b+1) x).flag = (2*fi.f+(side x).toNat)%8) :
    PhysicalStep (pool row) p a b c fi op W (fun x => w x / scale b c) mark where
  mode := d
  stored := stored
  side := side
  nn x := div_nonneg (nn x) (by unfold scale; positivity)
  cost j m := by
    have le := pool_contains hc (pos j m)
    exact ⟨(bound j m).1.trans le.1,(bound j m).2.trans le.2⟩
  link x nz := link x (fun e => nz (by rw [e,zero_div]))

theorem scale_up (b c : ℕ) (x : ℚ) : x ≤ scale b c * (x / scale b c) := by
  have pos : 0 < scale b c := by unfold scale; positivity
  rw [mul_div_cancel₀ _ pos.ne']

#print axioms pool_contains
#print axioms pool_fits
#print axioms side_ratio
#print axioms scale_up
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
end
