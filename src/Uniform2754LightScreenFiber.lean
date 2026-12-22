import Uniform2754LightScreenSigned

/-! UNTESTED. One stateless signer, built by choice, for a set of supported draws.

If `answerAt (mergeH G fib T) sk m` depends on the draw `(r,T)` only through the opening `opening d r T m`, for the supported draws (`uni`), then the signer that returns the
answer of any supported draw with the given opening (and none for an opening no supported draw reaches) agrees with the machine on every supported draw: `fiberSig_spec`.
It feeds `onPath_stateless`. Nothing here says the machine satisfies `uni`. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 310000
set_option maxRecDepth 2900

/-- UNTESTED. The answer of any supported draw with this opening, else none. -/
def fiberSig (G : Hash) (fib : FibTab) (sk : SecretKey) (d : Dig)
    (Sup : Starts → DigTab → Prop) : Message → Option (Salt × Answer) → Option Sig :=
  fun m o => if h : ∃ p : Starts × DigTab, Sup p.1 p.2 ∧ opening d p.1 p.2 m = o then
    answerAt (mergeH G fib h.choose.2) sk m else none

/-- UNTESTED. On supported draws the chosen signer gives the machine answer. -/
theorem fiberSig_spec (G : Hash) (fib : FibTab) (sk : SecretKey) (d : Dig)
    (Sup : Starts → DigTab → Prop)
    (uni : ∀ r T r' T', Sup r T → Sup r' T' → ∀ m, opening d r T m = opening d r' T' m →
      answerAt (mergeH G fib T) sk m = answerAt (mergeH G fib T') sk m)
    (r : Starts) (T : DigTab) (hs : Sup r T) (m : Message) :
    fiberSig G fib sk d Sup m (opening d r T m) = answerAt (mergeH G fib T) sk m := by
  unfold fiberSig
  have h : ∃ p : Starts × DigTab, Sup p.1 p.2 ∧ opening d p.1 p.2 m = opening d r T m :=
    ⟨(r,T),hs,rfl⟩
  rw [dif_pos h]
  obtain ⟨hs',he⟩ := h.choose_spec
  exact uni _ _ r T hs' hs m he

/-- UNTESTED. The physical environment with the chosen signer is on the path at every supported draw. -/
theorem onPath_fiber {S : Type} (G : Hash) (fib : FibTab) (tp : Coins) (sk : SecretKey) (d : Dig)
    (Sup : Starts → DigTab → Prop)
    (uni : ∀ r T r' T', Sup r T → Sup r' T' → ∀ m, opening d r T m = opening d r' T' m →
      answerAt (mergeH G fib T) sk m = answerAt (mergeH G fib T') sk m)
    (r : Starts) (T : DigTab) (hs : Sup r T) (p : Session) (i : ℕ) (s : S) :
    Local.OnPath (physicalEnv G fib tp (fun z m o => (fiberSig G fib sk d Sup m o,z)))
      (mergeH G fib T) sk d r T p i s :=
  onPath_stateless G fib tp (fiberSig G fib sk d Sup) sk d r T
    (fun m x y ho => by rw [← ho]; exact fiberSig_spec G fib sk d Sup uni r T hs m)
    (fun m ho => by rw [← ho]; exact fiberSig_spec G fib sk d Sup uni r T hs m) p i s

#print axioms fiberSig_spec
#print axioms onPath_fiber
end
end Short2755.Primary.RootGame.Alias29.External.Projection
