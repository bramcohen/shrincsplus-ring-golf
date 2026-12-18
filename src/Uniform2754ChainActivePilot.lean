import Uniform2754ChainActiveResponse
import Uniform2754ChainCompactEndUnits
namespace Uniform2754.ChainActive
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Group ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

theorem combineLe (d : Fin 4) (a b c e : ℕ) :
    combine d a b c e ≤ (Mix.spike a b c e:ℚ) := by
  have h0 : 8*(a:ℚ) ≤ Mix.spike a b c e + ((c:ℚ)+e) := by
    exact_mod_cast (show 8*a ≤ Mix.spike a b c e + (c+e) by unfold Mix.spike;omega)
  have h1 : 8*(b:ℚ) ≤ Mix.spike a b c e + (e:ℚ) := by
    exact_mod_cast (show 8*b ≤ Mix.spike a b c e + e by unfold Mix.spike;omega)
  have h2 : 4*(c:ℚ)+2*e ≤ (Mix.spike a b c e:ℚ) := by
    exact_mod_cast (show 4*c+2*e ≤ Mix.spike a b c e by unfold Mix.spike;omega)
  have h3 : 4*(e:ℚ) ≤ (Mix.spike a b c e:ℚ) := by
    exact_mod_cast (show 4*e ≤ Mix.spike a b c e by unfold Mix.spike;omega)
  fin_cases d <;> simp [combine] <;> linarith

theorem combineCap (d : Fin 4) (a b c e D : ℕ) (x : ℚ)
    (eq : 4*x = combine d ((a:ℚ)/D) ((b:ℚ)/D) ((c:ℚ)/D) ((e:ℚ)/D)) :
    x ≤ (Mix.spike a b c e:ℚ)/(4*D) := by
  have q : combine d ((a:ℚ)/D) ((b:ℚ)/D) ((c:ℚ)/D) ((e:ℚ)/D) =
      combine d a b c e/D := by fin_cases d <;> simp [combine] <;> ring
  rw [mul_comm (4:ℚ),←div_div]
  apply (le_div_iff₀ (by norm_num : (0:ℚ)<4)).mpr
  rw [mul_comm x,eq,q]
  exact div_le_div_of_nonneg_right (combineLe ..) (by positivity)

variable {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {s : H → Kind} {P : Finset H}

def pilotMatrix (p : End.Data) (m r : ℕ) := End.matrix (2+m) (p.blob r m)

theorem pilotHot (p : End.Data) {t : ℕ} {x : ↥P} (hot : Unique (fun j : ↥P => s j.val) x .fresh)
    (hn : centers s P = 2) (hm : P.card=2+(t+1)) (d : Fin 4) (i : ℕ) (high : Bool)
    (hk : population s .center = 2) (hx : population s .one = 0)
    (hy : population s .two = 0) (hh : population s .fresh = 2)
    (ok : Endpoints (n:=2) (t:=t) u 5 s P x (pilotMatrix p (t+1))) :
    activeRow u 5 s P t 1 false d (End.endpointTable p.dest high) i ≤ End.endpointAsk p i 1 t high := by
  rw [End.fresh]
  have q := hotBill hot hn hm d (End.endpointTable p.dest high) i ok
  simp only [pilotMatrix,End.pilot_bill p (population s) t 1 i _ high hk hx hy hh] at q
  exact combineCap d _ _ _ _ (End.D (t+1)) _ q

theorem pilotWarm (p : End.Data) {x : ↥P} (hot : Unique (fun j : ↥P => s j.val) x .older)
    (hn : centers s P = 2) (hm : P.card=2+1) (d : Fin 4) (i : ℕ) (high : Bool)
    (hk : population s .center = 2) (hx : population s .one = 0)
    (hy : population s .two = 0) (hh : population s .fresh = 2)
    (ok : Checked (2+1) 2 (roleGrid u 5 s P x (role 1)) (pilotMatrix p 1 1)) :
    activeRow u 5 s P 1 0 true d (End.endpointTable p.dest high) i = End.endpointW p i high := by
  rw [warmBill hot hn hm d _ i ok,End.tagged]
  exact End.pilot_bill p (population s) 1 0 i 1 high hk hx hy hh

theorem pilotPlain (p : End.Data) {t l : ℕ} (ne : l ≠ 1)
    (hn : centers s P = 2) (hm : P.card=2+(t+l)) (d : Fin 4) (i : ℕ) (high : Bool)
    (hk : population s .center = 2) (hx : population s .one = 0)
    (hy : population s .two = 0) (hh : population s .fresh = 2)
    (ok : Checked (2+(t+l)) 2 (grid u 5 s P false false 0) (pilotMatrix p (t+l) 0)) :
    activeRow u 5 s P t l false d (End.endpointTable p.dest high) i = End.endpointAsk p i l t high := by
  rw [plainBill ne hn hm d _ i ok,End.plain p i l t high ne]
  exact End.pilot_bill p (population s) t l i 0 high hk hx hy hh

#print axioms pilotHot
#print axioms pilotWarm
#print axioms pilotPlain
end
end Uniform2754.ChainActive
