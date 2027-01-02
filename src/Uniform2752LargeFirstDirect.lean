import Uniform2752LargeFirstTariff
import Uniform2752LargeFirstProduct

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Rank

/-- A fixed target direction pattern, with one target rank averaged jointly
over all initial helpers, new labels and the optional prescribed label. -/
def direct {n : ℕ} (ys : Fin n → Digits) (b : Fin 4 → Bool)
    (L : Law) (f : Option (Fin 4)) (i h : FirstState) (m : Fin 15) (p : Miss → ℚ) : ℚ :=
  let u := m.val - must f
  if L.feasible f i h m then
    let runs := ∑ x, rawRuns ys ⟨ys x,1⟩ b L.support f i.1.val u
      (fun D k => if k = h.1.val then p D else 0)
    ((L.price i.2 - i.1.val).descFactorial u : ℚ) *
      (runs / (L.words * (16*L.words)^(i.1.val+m.val) : ℕ)) /
        (4096^u * (u.factorial : ℚ))
  else 0

theorem direct_eq {n : ℕ} (ys : Fin n → Digits) (b : Fin 4 → Bool)
    (L : Law) (f : Option (Fin 4)) (i h : FirstState) (m : Fin 15) (p : Miss → ℚ) :
    direct ys b L f i h m p = bill (helperBook ys) L f i h m p := by
  unfold direct bill
  dsimp only
  split
  · rw [raw_eq]
    unfold targets denominator
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_mul_eq_div_div,← mul_div_assoc]
  · rfl

end Rank

namespace Tariff

abbrev Directions := Fin 11 → Fin 4 → Bool

def entry (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (b : Directions)
    (z : Fin 11) (f a : Option (Fin 4)) :=
  let i := t.state z.castSucc
  let h := t.state z.succ
  let s := (p.rates k).slots p.initial j z
  Rank.direct (Rank.digitsAt z) (b z) s.law f i h (t.arrivals z) (s.toll j z i h a)

def ordinary (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (b : Directions) (z : Fin 11) :=
  p.entry k j t b z none none

def changed (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (b : Directions) (z : Fin 11) :=
  ∑ a, (p.initial.free j (Front.slot z a) * p.entry k j t b z none (some a) +
    p.initial.force j (Front.slot z a) * p.entry k j t b z (some a) none)

def charge (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (b : Directions) :=
  let x := p.ordinary k j t b
  let h := t.state (Fin.last 11)
  (p.initial.normal * ∏ z, x z +
    ∑ i, p.changed k j t b i * ∏ z ∈ univ.erase i, x z) *
    (p.rates k).guard (decide (4 ≤ h.2.val)) h.1

theorem charge_eq (p : Tariff) (k : Fin 3) (q e j : ℕ) (t : Timeline)
    (ht : admissible k q e t) (b : Directions) :
    p.charge k j t b =
      scheduleBill (p.rates k) Rank.alphabet p.initial k q e j t := by
  let B := (p.rates k).exactFlow Rank.alphabet p.initial k j (past (fourth k q) e) e
  have yes (z : Fin 11) : localCap k e z (t.state z.castSucc) (t.state z.succ) (t.arrivals z) ∧
      (True ∨ localCap k (past (fourth k q) e) z (t.state z.castSucc)
        (t.state z.succ) (t.arrivals z)) :=
    ⟨(within_iff k e t).mpr ht.2.1 z,Or.inl trivial⟩
  have x : p.ordinary k j t b = plainAt B t.state t.arrivals := by
    funext z
    simp only [ordinary,entry,Rank.direct_eq,plainAt,B,Rates.exactFlow,buildPiece,
      Entry.cut,if_pos (yes z)]
    rfl
  have y : p.changed k j t b = changeAt B t.state t.arrivals := by
    funext z
    simp only [changed,entry,Rank.direct_eq,changeAt,B,Rates.exactFlow,buildPiece,
      Entry.cut,if_pos (yes z)]
    rfl
  unfold charge
  rw [x,y]
  rfl

end Tariff

namespace Cases

abbrev Block := Fin 11
abbrev Step := Fin 4

def block (d : ℕ) : Block := ⟨(d/4)%11,Nat.mod_lt _ (by decide)⟩
def step (d : ℕ) : Step := ⟨d%4,Nat.mod_lt _ (by decide)⟩

theorem block_slot (z : Block) (a : Step) : block (Front.slot z a) = z := by
  ext
  simp only [block,Front.slot]
  omega

theorem step_slot (z : Block) (a : Step) : step (Front.slot z a) = a := by
  ext
  simp only [step,Front.slot]
  omega

def payoff (x : Block → ℚ) (y w : Block → Step → ℚ) (g : ℚ) : Change → ℚ
  | .normal => (∏ z, x z) * g
  | .free d => y (block d) (step d) * (∏ z ∈ univ.erase (block d), x z) * g
  | .forced d => w (block d) (step d) * (∏ z ∈ univ.erase (block d), x z) * g

def mixture (v : Front) (j : ℕ) (f : Change → ℚ) :=
  v.zero * f .normal + ∑ i : Fin 6, v.mass i * quote f (i.val+1) j

theorem mixture_eq (v : Front) (j : ℕ) (hj : j ≤ 35) (x : Block → ℚ)
    (y w : Block → Step → ℚ) (g : ℚ) :
    mixture v j (payoff x y w g) =
      (v.normal * (∏ z, x z) + ∑ i, (∑ a, (v.free j (Front.slot i a) * y i a +
        v.force j (Front.slot i a) * w i a)) * ∏ z ∈ univ.erase i, x z) * g := by
  rw [mixture,← Front.mix_eq v j hj,add_mul,add_assoc,mul_assoc]
  simp only [Front.total,payoff,block_slot,step_slot,sum_mul,add_mul,mul_assoc,
    sum_add_distrib]

end Cases

namespace Tariff

def caseValue (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (b : Directions) :=
  let h := t.state (Fin.last 11)
  Cases.payoff (p.ordinary k j t b)
    (fun z a => p.entry k j t b z none (some a))
    (fun z a => p.entry k j t b z (some a) none)
    ((p.rates k).guard (decide (4 ≤ h.2.val)) h.1)

theorem case_independent (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline)
    (b d : Directions) :
    p.caseValue k j t b = p.caseValue k j t d := by
  have eq : p.ordinary k j t b = p.ordinary k j t d := by
    funext z
    simp only [ordinary,entry,Rank.direct_eq]
  simp only [caseValue,eq,entry,Rank.direct_eq]

theorem case_mixture (p : Tariff) (k : Fin 3) (q e j : ℕ) (t : Timeline)
    (ht : admissible k q e t) (hj : j < 36) (b : Directions) :
    Cases.mixture p.initial j (p.caseValue k j t b) =
      scheduleBill (p.rates k) Rank.alphabet p.initial k q e j t := by
  rw [← p.charge_eq k q e j t ht b]
  exact Cases.mixture_eq p.initial j (by omega) (p.ordinary k j t b)
    (fun z a => p.entry k j t b z none (some a))
    (fun z a => p.entry k j t b z (some a) none)
    ((p.rates k).guard (decide (4 ≤ (t.state (Fin.last 11)).2.val))
      (t.state (Fin.last 11)).1)

end Tariff

namespace Tariff

/-- The target directions may depend on the very near word being
averaged. Only the helper sum for a fixed word is direction independent. -/
theorem oriented (p : Tariff) (k : Fin 3) (q e j : ℕ) (t : Timeline)
    (ht : admissible k q e t) (hj : j < 36) (b : Directions)
    (dirs : (i : Fin 6) → (Fin (i.val+1+1) → Bool) → Directions) :
    p.initial.zero * p.caseValue k j t b .normal +
      (∑ i : Fin 6, p.initial.mass i *
        ((∑ w, p.caseValue k j t (dirs i w) (readWord (i.val+1) j w)) /
          (Fintype.card (Fin (i.val+1+1) → Bool) : ℚ))) =
        scheduleBill (p.rates k) Rank.alphabet p.initial k q e j t := by
  rw [← p.case_mixture k q e j t ht hj b]
  unfold Cases.mixture
  refine congrArg (p.initial.zero * p.caseValue k j t b .normal + ·)
    (sum_congr rfl fun i _ => congrArg (p.initial.mass i * ·) ?_)
  rw [← word_average]
  refine congrArg (· / (Fintype.card (Fin (i.val+1+1) → Bool) : ℚ))
    (sum_congr rfl fun w _ => ?_)
  rw [p.case_independent k j t (dirs i w) b]

end Tariff

#print axioms Rank.direct_eq
#print axioms Tariff.charge_eq
#print axioms Cases.mixture_eq
#print axioms Tariff.oriented
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
