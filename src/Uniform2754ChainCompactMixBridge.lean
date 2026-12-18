import Uniform2754ChainCompactMixState
namespace Uniform2754.ChainCompact.Mix
open Uniform2754.Small Short2755.Primary.RootGame.Alias29.Reentry
open ChainBins ChainBins.Group Paired.ChainHistory
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000
set_option exponentiation.threshold 100000

/-- The ordinary entry is exactly P, so delta is the actual singleton
correction even in the case where this difference is negative. -/
def offers (p : Input) (i : ℕ) : Rows := fun t l sw =>
  if sw then (taggedW p Cell.total i : ℚ)/denominator else P p i l t

theorem ordinary (p : Input) (i l t : ℕ) (hl : l ≤ 1) :
    localPrice (offers p i) l t = P p i l t := by
  interval_cases l <;> simp [localPrice,offers,hFee,spikeH]

theorem adjusted (p : Input) (i : ℕ) : delta (offers p i) = correction p i := by
  rfl

theorem aggregated (p : Input) (testOK : test p = true) (i : ℕ) (hi : i < 66)
    (u b : ℕ) (hr : rFee u b = 1) :
    diagonal 4 1 1 (estimate u b (offers p i)) ≤ price p i :=
  to_group p testOK i hi u b _ hr (fun l hl t _ => (ordinary p i l t hl).le)
    (adjusted p i).le

variable {H : Type} [Fintype H] [DecidableEq H]

theorem step (p : Input) (testOK : test p = true) (i : ℕ) (hi : i < 66)
    (u b : ℕ) (hr : rFee u b = 1) (s : H → Kind) (G : Table H)
    (hf : (pool s .free).card = 4) (hw : (pool s .older).card = 1)
    (hh : (pool s .fresh).card = 1) (symm : Symm G)
    (nz : ∀ v j, 0 ≤ G v j)
    (rows : Cover u b s G i (offers p i)) (t : H → Fin 4) :
    profile u b s t G i ≤ price p i := by
  apply (toRows symm nz rows t).trans
  rw [Group.total,hf,hw,hh]
  exact aggregated _ testOK _ hi _ _ hr

/-- The archive must contain each destination that the exact computation reads. -/
def validDetail (p : Input) (r t l : ℕ) : Bool :=
  let xs := p.rows r (if r=0 then t+l else t+l-1)
  checkList (detail p r t l) &&
  xs.all fun o => decide (o.a + o.b ≤ start.k+t+l) && present p.dst (next start t l o)

def validSpill (p : Input) (t l : ℕ) : Bool :=
  (p.rows 0 (t+l)).all fun o => decide (o.a+o.b ≤ start.k+t+l ∧ debit start l o ≤ 17)

def guard (p : Input) : Bool :=
  present p.src start && validDetail p 1 1 0 &&
  (List.range 5).all (fun t => validDetail p 0 t 0) &&
  (List.range 4).all (fun t => [1,2,5,6].all fun r => validDetail p r t 1) &&
  validSpill p 4 1 && validSpill p 5 0 && validSpill p 5 1

#print axioms aggregated
#print axioms step
end Uniform2754.ChainCompact.Mix
