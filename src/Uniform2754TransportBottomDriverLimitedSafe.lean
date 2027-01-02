import Uniform2754TransportBottomDriverExact
namespace Uniform2754.Compiler
noncomputable section
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins meter meter_bind meter_hash metered execute)
open scoped Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
variable {sz : Sizes} (pg : Programs sz) (h : Hash) (tp : Coins) (sk : SecretKey)
    (adv : Adversary sz) (pk : PublicKey)

abbrev Play (sz : Sizes) := OracleComp (Interface sz) (Option (Forgery sz))
def restrict : Play sz → ℕ → Play sz :=
  OracleComp.construct (fun a _ => pure a) fun q _ next L =>
    match q,next with
    | .inl a,next => (Interface sz).query (.inl a) >>= fun v => next v L
    | .inr m,next => match L with
      | 0 => pure none
      | l+1 => (Interface sz).query (.inr m) >>= fun v => next v l

def limited : Adversary sz := fun key => restrict (adv key) LIFETIME

theorem restrict_eval (p : Play sz) (u i L : ℕ)
    (ok : (replay pg h tp sk p u i).1.2.length ≤ L) :
    replay pg h tp sk (restrict p L) u i = replay pg h tp sk p u i := by
  induction p using OracleComp.inductionOn generalizing u i L with
  | pure => rfl
  | query_bind q k ih =>
    simp only [replay,restrict,OracleComp.construct_query_bind] at ih ok ⊢
    cases q with
    | inl q =>
      cases q with
      | inl n =>
        simp only [reply,List.nil_append,OracleComp.construct_query_bind] at ih ok ⊢
        rw [ih _ _ _ L ok]
      | inr j =>
        simp only [reply,List.nil_append,OracleComp.construct_query_bind] at ih ok ⊢
        rw [ih _ _ _ L ok]
    | inr m =>
      simp only [reply,List.length_append,List.length_cons,List.length_nil] at ok
      cases L with
      | zero => omega
      | succ L =>
        simp only [reply,OracleComp.construct_query_bind] at ih ⊢
        rw [ih (evalWithAnswerFn h (pg .sign (sk,m))) (u+calls h (pg .sign (sk,m))) i L (by omega)]
end
noncomputable section
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins meter meter_bind meter_hash metered execute)
open scoped Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
variable {sz : Sizes} (pg : Programs sz) (h : Hash) (tp : Coins) (sk : SecretKey)
    (adv : Adversary sz) (pk : PublicKey)

theorem within (z : Option (Forgery sz) × SigningLog sz) (u i : ℕ)
    (ok : (meter h tp (resolve pg pk z) u i).1 = true) : z.2.WithinLifetime := by
  rcases z with ⟨_|v,log⟩
  · change false = true at ok
    contradiction
  simp only [resolve,meter_bind,meter_hash] at ok
  have he : (decide log.WithinLifetime && evalWithAnswerFn h (checkForgery pg pk log v)) = true := ok
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp he).1

theorem limited_exact (kg : evalWithAnswerFn h (pg .keygen sk) = some pk)
    (win : (execute h tp (count (after pg sk adv) 0) 0).1 = true) :
    execute h tp (count (after pg sk (limited adv)) 0) 0 =
      execute h tp (count (after pg sk adv) 0) 0 := by
  let u := calls h (pg .keygen sk)
  have eq (a : Adversary sz) :
      meter h tp (_root_.Alias29.Contest.interact pg sk a pk) u 0 = replay pg h tp sk (a pk) u 0 :=
    replay_eq pg h tp sk (a pk) u 0
  simp only [metered,after,meter_bind,meter_hash,kg,Nat.zero_add] at win ⊢
  rw [eq adv] at win
  rw [eq (limited adv),eq adv]
  let z := replay pg h tp sk (adv pk) u 0
  have ok := within pg h tp pk z.1 z.2.1 z.2.2 win
  have e := restrict_eval pg h tp sk (adv pk) u 0 LIFETIME ok
  unfold limited
  rw [e]
end
noncomputable section
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins meter meter_bind meter_hash metered execute)
open scoped Classical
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
end
end Uniform2754.Compiler
