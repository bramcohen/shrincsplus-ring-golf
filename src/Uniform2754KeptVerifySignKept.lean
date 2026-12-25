import Uniform2754KeptVerifySign

/-! The Kept instance of `Uniform2754KeptVerifySign`: the concrete codec as a `Wire` and the
equalities that identify `run`, `sign` and `verify` of `Kept` with their abstract versions, then
`verify_accepts_sign` for `programs z`.  Kept in its own module because it names the concrete
2,754-byte buffer; the abstract module does not. -/
namespace Alias29.U2754.Images.Kept
open ShrincsGolf OracleComp OracleSpec Alias29.Contest
open Alias29.U2754.Images.Format (Sig)
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
set_option exponentiation.threshold 24000

open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (secretAt msg start)
noncomputable section
attribute [local irreducible] secretAt msg

attribute [local irreducible] pack unpack

variable {S : Type} (z : Code S) {V : Hash → SecretKey → Message → S → Prop}

/-- The concrete codec as a `Wire`; the proofs name only `recover`. -/
def kw : Wire Buffer := ⟨pack, unpack, recover⟩

theorem arun_eq (sk : SecretKey) (m : Message) :
    ∀ (n k : ℕ) (s : S) (t : Salt), run z sk m n k s t = arun z kw sk m n k s t := by
  intro n
  induction n with
  | zero => intro k s t; rfl
  | succ n ih =>
    intro k s t
    cases k with
    | zero => rfl
    | succ k =>
      simp only [run, arun]
      refine congrArg _ (funext fun y => congrArg _ (funext fun a => ?_))
      cases a with
      | skip => exact ih _ _ _
      | retry u => exact ih _ _ _
      | issue b => simp only [kw]

theorem asign_eq (sk : SecretKey) (m : Message) : sign z sk m = asign z kw sk m := by
  unfold sign asign
  refine congrArg _ (funext fun a => congrArg _ (funext fun o => ?_))
  cases o with
  | none => rfl
  | some s => exact arun_eq z sk m _ _ _ _

theorem kw_unpack : kw.unpack = unpack := rfl

theorem averify_eq (m : Message) (pk : PublicKey) (buf : Buffer) :
    verify z m pk buf = averify z kw m pk buf := by
  cases hu : unpack buf with
  | none => simp only [verify, averify, kw_unpack, hu]
  | some b => simp only [verify, averify, kw_unpack, hu]

/-- At the level of the ideal programs: if keygen gives `pk` and sign gives `buf`, verify
accepts. -/
theorem verify_accepts_sign (hz : HonestCheck z V) (h : Hash) (sk : SecretKey) (m : Message)
    (pk : PublicKey) (buf : Buffer)
    (hk : evalWithAnswerFn h (programs z .keygen sk) = some pk)
    (hs : evalWithAnswerFn h (programs z .sign (sk, m)) = some buf) :
    evalWithAnswerFn h (programs z .verify (m, pk, buf)) = some () := by
  change evalWithAnswerFn h (z.key sk) = some pk at hk
  change evalWithAnswerFn h (sign z sk m) = some buf at hs
  rw [asign_eq] at hs
  change evalWithAnswerFn h (verify z m pk buf) = some ()
  rw [averify_eq]
  exact asign_accepts z kw (HonestCheck.toHonest z kw hz) h sk m pk buf hk hs

end
end Alias29.U2754.Images.Kept
