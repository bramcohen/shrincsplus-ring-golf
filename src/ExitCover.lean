import ExitData
namespace Short2755.Primary.Exit
open Windows Pooled Credit ShrincsGolfCandidate.CodeW
set_option exponentiation.threshold 100000
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000

def collision (xs : List ℕ) := (xs.map (fun n => n*n)).sum
def wordPairs := collision wt0 * collision wt1
def topMatch (k : ℕ) : ℚ := (wordPairs : ℚ) / (256*(16*2^k)*255^4 : ℕ)
def perCell (k q price : ℕ) : ℚ :=
  (q : ℚ) * topMatch k * (price/2^184 : ℚ) * 2^200 / Second.at2 Second.Mt k q

def selected (w : Row) : ℚ :=
  let ns : List ℚ := (splitWeights w).zipWith (fun v r =>
    v.1 * perCell 0 r.1 r.2.1 + v.2 * perCell 1 r.1 r.2.1) lastRows
  ns.sum / 10^12

theorem caps (w : Row) (hw : w ∈ tightTable) :
    (splitWeights w).length = lastRows.length ∧
    (splitWeights w).map (fun v => v.1+v.2) = (weights w).map Prod.fst ∧
    0 ≤ selectM w ∧ selected w ≤ (42/1000)*selectM w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

-- One atom per helper history, with a disjoint partition of its target
-- mass. The split is inside the history. It makes no independence claim.
structure Slice where
  p : ℚ
  hit : ℚ
  rest : ℚ
  hp : 0 ≤ p
  hh : 0 ≤ hit
  hr : 0 ≤ rest

def whole (a : Slice) : Atom := ⟨a.p,a.hit+a.rest,a.hp,add_nonneg a.hh a.hr⟩
def other (a : Slice) : Atom := ⟨a.p,a.rest,a.hp,a.hr⟩
def paid (a : Slice) := a.p*a.hit

theorem addCost (xs : List Slice) :
    E (xs.map whole) id = (xs.map paid).sum + E (xs.map other) id ∧
    E (xs.map whole) excess ≤ (xs.map paid).sum + E (xs.map other) excess := by
  induction xs with
  | nil => simp [E]
  | cons a xs ih =>
    have h : excess (a.hit+a.rest) ≤ a.hit + excess a.rest := by
      unfold excess
      apply max_le
      · linarith only [le_max_left (a.rest-39/100) 0]
      · exact add_nonneg a.hh (le_max_right _ _)
    have hp := mul_le_mul_of_nonneg_left h a.hp
    simp only [List.map_cons,List.sum_cons,E,whole,other,paid,id_eq] at ih ⊢
    constructor
    · linarith only [ih.1]
    · linarith only [ih.2,hp]

theorem fits {w : Row} (hw : w ∈ tightTable) {xs : List Slice} {ys : List Atom}
    (bound : (xs.map paid).sum ≤ selected w)
    (mean : E (xs.map other) id ≤ (958/1000)*selectM w)
    (tail : E (xs.map other) excess ≤ (185/1000)*selectM w)
    (inactive : E ys id ≤ restM w) (charge : E ys psi ≤ restCost w) :
    E (xs.map whole ++ ys) id ≤ (t w).m ∧ E (xs.map whole ++ ys) psi ≤ cap w := by
  have h := bound.trans (caps w hw).2.2.2
  obtain ⟨a,b⟩ := addCost xs
  apply Pooled.join hw _ (Or.inr (Or.inl _)) inactive charge
  · linarith only [a,h,mean]
  · linarith only [b,h,tail]

structure Remaining (w : Row) (xs : List Slice) (ys : List Atom) : Prop where
  bound : (xs.map paid).sum ≤ selected w
  mean : E (xs.map other) id ≤ (958/1000)*selectM w
  tail : E (xs.map other) excess ≤ (185/1000)*selectM w
  inactive : E ys id ≤ restM w
  charge : E ys psi ≤ restCost w

theorem fromSlices (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (xs : Row → List Slice) (ys : Row → List Atom)
    (inputs : ∀ w ∈ tightTable, Remaining w (xs w) (ys w))
    (rates : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      Ready w ((xs w).map whole ++ ys w) → ∀ data, momentsOK data w →
      ∃ a e : ℚ, p ≤ allowance * combined131 q a e ∧
        a ≤ tier*(q*tape131 .single w)+2/2^160 ∧ e ≤ q*early131 w) :
    p ≤ q * ((999818/10^6)/2^127) := by
  refine pooledBound q low high p (fun w => (xs w).map whole ++ ys w) ?_ ?_ rates
  · intro w hw
    obtain ⟨hb,hm,ht,hi,hc⟩ := inputs w hw
    exact (fits hw hb hm ht hi hc).1
  · intro w hw
    obtain ⟨hb,hm,ht,hi,hc⟩ := inputs w hw
    exact (fits hw hb hm ht hi hc).2
#print axioms caps
#print axioms fits
#print axioms fromSlices
end Short2755.Primary.Exit
