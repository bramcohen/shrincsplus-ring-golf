import Uniform2752Unrank

/-! Four count and rank checks for the 2,752-byte sums in PR #57.
The digit geometry and folding schedule come from Uniform2753CountScreen.
The target sum is independent of the schedule, the search list lengths
and the number of leaves. See tools/check_hypertree_2752.py for an
independent visited-pair DP and for checking trial sums and offer counts. -/

namespace Uniform2752.CountScreen
open Uniform2753.CountScreen (Row)
open Finset

/-- The last two columns are upper bounds in units of 10⁻¹⁰ and 10⁻⁴. -/
structure Data where
  target : ℕ
  offers : ℕ
  nx : ℕ
  ns : ℕ
  screened : ℕ
  carries : ℕ
  multiplier : ℕ
  share : ℕ

def data : ℕ → Data
  | 0 => ⟨435, 722181, 3200990800998976256042389329134010,
      3200914182898625213661543311174583, 3199870010607987969621066592200204,
      54398, 11921100467, 9039⟩
  | 1 => ⟨396, 898520, 3133848225165727269093951078903182,
      3133767108444647209476361534146873, 3127270784207558939199338161207618,
      55563, 11974504509, 8241⟩
  | 2 => ⟨434, 1090041, 3125430406857011707020086152918290,
      3125354490480436377892997946621546, 3124360516055023266339040816760370,
      55713, 11976707271, 8614⟩
  | _ => ⟨397, 1328199, 3148529139868753445447607718517575,
      3148449763139801128391180769370194, 3141662660077027915844630148661146,
      55304, 11963683173, 6735⟩

def newV (l : ℕ) := (data l).target
def newNX (l : ℕ) := (data l).nx
def newNS (l : ℕ) := (data l).ns
def newCT (l : ℕ) := (data l).carries

def row (l s : ℕ) : Row := { Uniform2753.CountScreen.layer l with target := s }
def layer (l : ℕ) := row l (newV l)

/-- Pin the four sums, lengths and the local width of every position. -/
theorem geometry :
    [newV 0, newV 1, newV 2, newV 3] = [435,396,434,397] ∧
    (∀ l < 4, (layer l).plain + 9 = 21 + l % 2) ∧
    (∀ l < 4, ∀ i, (layer l).widths i =
      if l % 2 = 0 then 54 else if l = 3 ∧ i.val = 0 then 42 else 43) := by
  decide +kernel

theorem screened_iff {l : ℕ} (hl : l < 4) (s : ℕ) (d : (row l s).Word) :
    (row l s).Screened d ↔ (row l s).Valid d ∧ (row l s).Visits d ∧
      (univ.filter fun i => (row l s).start d i = 0).card ≤ 2 := by
  have hf : (row l s).FirstVisits := Uniform2753.CountScreen.firstVisits l hl
  unfold Row.Screened
  refine and_congr_right fun h => ?_
  rw [(row l s).covers_iff_visits hf h, (row l s).starts_eq_zero_count h]

def Census (r : Row) (a : Data) : Prop :=
  r.Fits ∧ r.census = (a.nx, a.ns, a.screened)
instance (r : Row) (a : Data) : Decidable (Census r a) := by unfold Census; infer_instance

theorem Census.counts {r : Row} {a : Data} (h : Census r a) :
    r.words.card = a.nx ∧ r.admissible.card = a.ns ∧ r.selected.card = a.screened := by
  simpa only [Prod.mk.injEq] using (r.census_eq h.1).symm.trans h.2

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
set_option exponentiation.threshold 100000 in
theorem checked : ∀ l < 4, Census (layer l) (data l) := by decide +kernel

theorem counts {l : ℕ} (hl : l < 4) :
    (layer l).words.card = newNX l ∧ (layer l).admissible.card = newNS l ∧
    (layer l).selected.card = (data l).screened :=
  (checked l hl).counts

/-- The decoder uses the original full word space, including unscreened ranks. -/
def unrank (r : Row) : ℕ → r.Word := Rank.decode r.widths r.target
def rank (r : Row) : r.Word → ℕ := Rank.encode r.widths r.target

theorem unrank_bij (r : Row) : Set.BijOn (unrank r) ↑(range r.words.card) ↑r.words :=
  Rank.decode_bij r.widths r.target

theorem unrank_ok {l i : ℕ} (hl : l < 4) (hi : i < newNX l) :
    let d := unrank (layer l) i
    (∀ j, d j < (layer l).widths j) ∧ (∑ j, d j) = newV l ∧ rank (layer l) d = i := by
  rw [← (counts hl).1] at hi
  obtain ⟨mem, back⟩ := Rank.decode_spec (layer l).widths (newV l) i hi
  exact ⟨(Rank.mem_words.mp mem).1, (Rank.mem_words.mp mem).2, back⟩

theorem rank_ok {l : ℕ} (hl : l < 4) (d : (layer l).Word) (h : (layer l).Valid d) :
    rank (layer l) d < newNX l ∧ unrank (layer l) (rank (layer l) d) = d := by
  rw [← (counts hl).1]
  exact Rank.encode_spec (layer l).widths (newV l) d (((layer l).mem_words d).mpr h)

#print axioms geometry
#print axioms screened_iff
#print axioms Census.counts
#print axioms checked
#print axioms counts
#print axioms unrank_bij
#print axioms unrank_ok
#print axioms rank_ok
end Uniform2752.CountScreen
