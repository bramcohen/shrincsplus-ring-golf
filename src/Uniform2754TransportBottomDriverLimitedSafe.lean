import Uniform2754TransportBottomDriverCut
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins meter meter_bind meter_hash metered execute)
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
variable {sz : Sizes} (pg : Programs sz) (h : Hash) (tp : Coins) (sk : SecretKey)
    (adv : Adversary sz) (pk : PublicKey)

def Raw.Safe : Raw sz Bool → ℕ → Prop :=
  Raw.rec (motive:=fun _ => ℕ → Prop) (fun _ _ => True)
    (fun _ _ next L => ∀ v, next v L)
    (fun _ _ next L => match L with | 0 => False | l+1 => ∀ v, next v l)

theorem hash_safe {A : Type} (p : OracleComp HashSpec A) (f : A → Raw sz Bool)
    (L : ℕ) (hf : ∀ a, (f a).Safe L) : (hashTree f p).Safe L := by
  induction p using OracleComp.inductionOn with
  | pure a => exact hf a
  | query_bind q k ih => exact ih

theorem safe_finish (result : Option (Forgery sz)) (log : SigningLog sz) (L : ℕ) :
    (finish pg pk result log).Safe L := by
  cases result with
  | none => trivial
  | some v => exact hash_safe _ _ L (fun _ => trivial)

theorem safe_play (p : Play sz) (L i : ℕ) (log : SigningLog sz) :
    (playerTree tp (finish pg pk) (restrict p L) i log).Safe L := by
  induction p using OracleComp.inductionOn generalizing L i log with
  | pure a => exact safe_finish pg pk a log L
  | query_bind q k ih =>
    cases q with
    | inl q =>
      cases q with
      | inl n => exact ih (Short2755.Primary.RootGame.Alias29.External.Projection.coin tp i n) L (i+1) log
      | inr j => exact fun v => ih v L i log
    | inr m =>
      cases L with
      | zero => trivial
      | succ L => exact fun v => ih v L i (log ++ ([⟨m,v⟩] : SigningLog sz))

theorem limited_safe : (compile pg (limited adv) tp pk).Safe LIFETIME :=
  safe_play pg tp pk (adv pk) LIFETIME 0 []
#print axioms limited_safe
end
end Uniform2754.Compiler
