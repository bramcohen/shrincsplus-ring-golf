import Alias29ColumnAlign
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
set_option exponentiation.threshold 10000
variable {S : Type} (w : Env S) (h : Hash) (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
variable (tp : Coins) (u i : ℕ)
def paste (L : Log) (z : (Option Submit × Log) × ℕ × ℕ) :=
  ((z.1.1, L ++ z.1.2), z.2)

theorem sc_query (j : FSpec.Domain) (f : FSpec.Range j → Session) :
    scripted h tp sk (FSpec.query j >>= f) u i =
      let z := respond h tp sk u i j
      paste z.1.2 (scripted h tp sk (f z.1.1) z.2.1 z.2.2) := by
  unfold scripted paste
  rw [OracleComp.construct_query_bind]

theorem paste_nil (z : (Option Submit × Log) × ℕ × ℕ) : paste [] z = z := by
  simp only [paste, List.nil_append,Prod.mk.eta]

def put (m : Message) := paste [⟨m,answerAt h sk m⟩]
attribute [local irreducible] scripted paste
theorem sc_coin (n : ℕ) (f : Fin (n+1) → Session) :
    scripted h tp sk (FSpec.query (.inl (.inl n)) >>= f) u i =
      scripted h tp sk (f (coin tp i n)) u (i+1) := by
  rw [sc_query];simp only [respond,paste_nil,put]
theorem sc_hash (j : Query) (f : BitVec 256 → Session) :
    scripted h tp sk (FSpec.query (.inl (.inr j)) >>= f) u i =
      scripted h tp sk (f (h j)) (u+1) i := by
  rw [sc_query];simp only [respond,paste_nil,put]
theorem sc_sign (m : Message) (f : Option Sig → Session) :
    scripted h tp sk (FSpec.query (.inr m) >>= f) u i =
      put h sk m (scripted h tp sk (f (answerAt h sk m)) (u+usedAt h sk m) i) := by
  rw [sc_query];simp only [respond,paste_nil,put]
#print axioms sc_sign
end
end Short2755.Primary.RootGame.Alias29.External.Projection
