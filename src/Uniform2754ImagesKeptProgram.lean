import Uniform2754ImagesKeptBytes
import Alias29ColumnSaltAddress
namespace Alias29.U2754.Images.Kept
open ShrincsGolf OracleComp OracleSpec Alias29.Contest
open Alias29.U2754.Images.Format (Sig)
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
set_option exponentiation.threshold 24000

open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (secretAt msg start)
noncomputable section
attribute [local irreducible] secretAt msg

abbrev Effect (A : Type) := OracleComp HashSpec A
abbrev RawDigest := BitVec 256
def stamp (t : Salt) (b : Sig) : Sig :=
  { b with salt := ⟨t.val,by exact ZMod.val_lt t⟩ }
def salt (b : Sig) : Salt := b.salt.val
theorem stamped (t : Salt) (b : Sig) : salt (stamp t b) = t := ZMod.natCast_zmod_val t
inductive Decision (S : Type) where
  | skip
  | retry (s : S)
  | issue (s : Sig)

structure Code (S : Type) where
  key : SecretKey → Effect (Option PublicKey)
  prepare : SecretKey → Effect (Option S)
  visit : SecretKey → Message → S → ℕ → Salt → RawDigest → Effect (Decision S)
  check : Message → PublicKey → Sig → RawDigest → Effect Bool

variable {S : Type} (z : Code S) (sk : SecretKey) (m : Message)
def run : ℕ → ℕ → S → Salt → Effect (Option Buffer)
  | 0,_,_,_ => pure none
  | _+1,0,_,_ => pure none
  | n+1,k+1,s,t => do
    let y ← hQuery (msg t m)
    let a ← z.visit sk m s k t y
    match a with
    | .skip => run n (k+1) s (t+1)
    | .retry u => run n k u (t+1)
    | .issue b => pure (some (pack (stamp t b)))

def sign : Effect (Option Buffer) := do
  let a ← hQuery (secretAt sk m)
  let some s ← z.prepare sk | return none
  run z sk m (2^26) 26 s (start a)
def verify (pk : PublicKey) (buf : Buffer) : Effect (Option Unit) := do
  let some b := unpack buf | return none
  let y ← hQuery (msg (salt b) m)
  if ← z.check m pk b y then return some () else return none
def programs : Programs size
  | .keygen,sk => z.key sk
  | .sign,(sk,m) => sign z sk m
  | .verify,(m,pk,b) => verify z m pk b
#print axioms programs

end
end Alias29.U2754.Images.Kept

