import FlowResult
namespace Short2755.Primary.Trio.Track.Block.Flow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

variable (s : ℕ) (hs : 0 < s)
include hs in
theorem lower (x : ℚ) (hx : 0 ≤ x) : decode s ⌊x*s⌋₊ ≤ x :=
  (div_le_iff₀ (by positivity : (0:ℚ)<s)).2 (Nat.floor_le (by positivity))
include hs in
theorem upper (x : ℚ) : x ≤ decode s ⌈x*s⌉₊ :=
  (le_div_iff₀ (by positivity : (0:ℚ)<s)).2 (Nat.le_ceil _)

def directed (s : ℕ) (b : Bool) (x : ℚ) := if b then ⌊x*s⌋₊ else ⌈x*s⌉₊
variable (q : ℕ) (seven : Bool) (w : Kernel) (f : ℕ → Curve)
def top (k : ℕ) := roof (fun j : Fin 243 => f k j.val)

def canonical : Table where
  scale := s
  positive := hs
  start := fun b k => directed s b (startCount q k)
  link := fun b t a r => directed s b (a.coeff q t r seven)
  shift := fun b t k r i d => directed s b (if b then w.edge t k r i d
    else ∑ e ∈ range 54, w.edge t k r i e)
  finish := fun b k j => directed s b (if b then top f k - f k j else top f k)

theorem fitsCanonical : Fits (canonical s hs q seven w f) q seven w f := by
  constructor
  · intro k _
    exact ⟨lower s hs (startCount q k) (by unfold startCount binMass; positivity),
      upper s hs (startCount q k)⟩
  · intro k j _ hj
    have h : f k j ≤ top f k := roofAt (fun j : Fin 243 => f k j.val) ⟨j,by omega⟩
    have he := lower s hs (top f k - f k j) (sub_nonneg.mpr h)
    have hu := upper s hs (top f k)
    have hh : f k j + decode s ⌊(top f k - f k j)*s⌋₊ ≤ decode s ⌈top f k*s⌉₊ := by linarith
    simpa only [canonical,directed,if_true,Bool.false_eq_true,if_false] using hh
  · intro t _ a r _
    exact ⟨lower s hs _ (capNN q (Step.mk a r 0) seven t),upper s hs (a.coeff q t r seven)⟩
  · intro t _ k r i _ _
    exact ⟨upper s hs (∑ d ∈ range 54, w.edge t k r i d),
      fun d _ => lower s hs _ (w.pos t k r i d)⟩

#print axioms fitsCanonical
end
end Short2755.Primary.Trio.Track.Block.Flow
