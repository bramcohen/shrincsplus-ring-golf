import WordGate
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local irreducible] edge lowPos other Rank.endpoint pos Rank.digit grant requirement vectorMax

def accepted (s : Index) (u : Vec) := univ.filter fun a => requirement s a ≤ u
def rankRatio (s : Index) (u : Vec) : ℚ := (accepted s u).card / (255:ℚ)
def locate (r : ℚ) : Option Knot :=
  if h : 1/255 ≤ r ∧ r ≤ 1 then some (bracket h.1 h.2) else none
def jump (o : Option Knot) (d : ℕ) : ℚ :=
  match o with
  | none => 0
  | some k => (if d=k.j then k.t*rho^k.j else 0) +
      (if d=k.j+1 then (1-k.t)*rho^(k.j+1) else 0)

theorem jumpNN (o : Option Knot) (d : ℕ) : 0 ≤ jump o d := by
  cases o with
  | none => exact le_rfl
  | some k =>
    have t := k.t0
    have u := sub_nonneg.mpr k.t1
    have y := rhoP
    rw [jump]
    split_ifs <;> positivity

theorem bracketLimit {x : ℚ} (hx : 1/255 ≤ x) (hy : x ≤ 1) :
    (bracket hx hy).j ≤ 52 := by
  unfold bracket
  simp only
  apply Nat.find_min'
  exact le_trans (by decide +kernel : rho^(52+1) ≤ 1/255) hx

theorem unfoldAction (x : ℚ) (g : Curve) (j : ℕ) :
    action (locate x) g j =
      ∑ d ∈ range 54, jump (locate x) d * g (min 242 (j+d)) := by
  rw [locate]
  split
  · rename_i h
    have u := bracketLimit h.1 h.2
    let k := bracket h.1 h.2
    have a : k.j ∈ range 54 := mem_range.mpr (u.trans_lt (by decide))
    have b : k.j+1 ∈ range 54 := mem_range.mpr (Nat.succ_lt_succ (u.trans_lt (by decide)))
    change action (some k) g j = ∑ d ∈ range 54, jump (some k) d * g (min 242 (j+d))
    simp only [jump,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',a,b,if_true,action]
  · simp [action,jump]

variable (i : Fin 31) (x : Phys) (B : Fin (load i) → Path)
def actualMax (s : Index) (w : Column i) := vectorMax (fun j => grant x (B j) s (w j))

theorem rankMatch (hi : layer i=0) (s : Index) (w : Column i) :
    cuts i B (fun _ => w) x s = rankRatio s (actualMax i x B s w) := by
  unfold cuts ratioAt
  rw [hi,pow_zero,mul_one]
  simp only [umean,digitTest,Word,Fintype.card_fin,Nat.cast_ofNat,sum_boole]
  rfl

theorem pickRank (hi : layer i=0) (s : Index) (w : Column i) :
    pick i B x s w = locate (rankRatio s (actualMax i x B s w)) := by
  rw [←rankMatch i x B hi,pick,locate]
  split
  · rename_i h
    rw [dif_pos ⟨rankSmall _ _ _ _ _ h,(limits _ _ _ _ _).2⟩]
  · rename_i h
    push Not at h
    rw [dif_neg (by rw [h];norm_num)]

#print axioms pickRank
#print axioms unfoldAction
end
end Short2755.Primary.Trio.Track.Block
