import SignLogInstalledGridTemplate2752

/-! Recover the exact physical index from a permutation of the ticket pool. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf Finset OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2752
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable Laws)
open _root_.Uniform2752.Reader.Prep (Tags)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ev_const)
open _root_.Alias29.U2754.Images (request unpackCoefficients install RawTable layouts_card select gather gather_bij read_installed untouched)
open _root_.Alias29.Contest (footprint)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Windows (biasFactor)
open scoped Classical BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 10000

section
variable {A L Z I E X : Type} [Fintype A] [Fintype Z] [Fintype I] [Fintype E]
    [Fintype X] [DecidableEq L] [DecidableEq A] [DecidableEq Z] [DecidableEq I]

def readIndex {l : A → L} {wt : I → ℚ} (t : Population l wt Z E) : A × Z × I :=
  (t.1.1,t.2.1,t.2.2.1.1)

theorem ticket_count [Nonempty A] [Nonempty E]
    (l : A → L) (wt : I → ℚ) (nn : ∀ i, 0 ≤ wt i) (one : ∑ i, wt i = 1)
    (e : X ≃ Population l wt Z E) (x : A × Z × I) :
    ((univ.filter fun w => readIndex (e w) = x).card : ℚ) / Fintype.card X =
      atomMass l (univ.image l).card wt x := by
  obtain ⟨r,z,i⟩ := x
  let test := fun t : A × Z × I => if t = (r,z,i) then (1 : ℚ) else 0
  have left : ((univ.filter fun w => readIndex (e w) = (r,z,i)).card : ℚ) / Fintype.card X =
      𝔼 w, test (readIndex (e w)) := by
    rw [Fintype.expect_eq_sum_div_card]
    unfold test
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [left]
  refine Eq.trans (Fintype.expect_equiv e _ (fun t => test (readIndex t)) (fun _ => rfl)) ?_
  rw [show (𝔼 t : Population l wt Z E, test (readIndex t)) =
      𝔼 t : Tickets (rawMass l), 𝔼 u : Z × Tickets wt × E, test (t.1,u.1,u.2.1.1) from
        prodMean (fun t : Population l wt Z E => test (readIndex t))]
  have inner (a : A) (b : Z) : (𝔼 u : Tickets wt × E, test (a,b,u.1.1)) =
      if a = r then (if b = z then wt i else 0) else 0 := by
    rw [prodMean]
    simp only [ignoreMean]
    rw [tickets_mean wt nn one (fun j => test (a,b,j))]
    by_cases ha : a = r <;> by_cases hb : b = z <;>
      simp [test,ha,hb,mul_ite]
  have next (a : A) : (𝔼 u : Z × Tickets wt × E, test (a,u.1,u.2.1.1)) =
      if a = r then wt i / Fintype.card Z else 0 := by
    rw [prodMean]
    simp only [inner]
    rw [Fintype.expect_eq_sum_div_card]
    by_cases ha : a = r <;> simp [ha]
  simp only [next]
  rw [tickets_mean _ (raw_nn l) (raw_one l)
    (fun a => if a = r then wt i / Fintype.card Z else 0)]
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,rawMass,atomMass]
  ring
end

section Index
variable {Ω K V : Type} [Fintype Ω] {D : Finset Query} {N : ℕ}
    (B : Draw Ω K V N D) (a : Adversary SignerLog.sub.sizes)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk b, request (σ sk) b ∈ D)
    (i j : Half)

def physicalOfPool {H : Type} [Fintype H] [Nonempty H] (e : Ω ≃ Pool a D H)
    (table : ∀ w, B.before w i j = source a D H σ sites (key i j) (e w))
    (coin : ∀ w, B.coins w = privateTape a D H (e w)) : Physical B a σ sites i j where
  index w := readIndex (e w)
  count x := by
    have : Nonempty RawTable := ⟨gather (fun _ => 0)⟩
    rw [← layouts_card]
    exact ticket_count unpackCoefficients (coinSample a).law.wt (coinSample a).law.pos
      (coinSample a).law.unit e x
  raw w := by
    rw [table]
    exact read_installed (σ (key i j)) D (sites (key i j)) (e w).1.1 (e w).2.1
  ordinary w x h := by
    rw [table]
    exact untouched (σ (key i j)) D (sites (key i j)) (e w).1.1 (e w).2.1 x h
  privateCoin := coin

#print axioms ticket_count
#print axioms physicalOfPool
end Index
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
