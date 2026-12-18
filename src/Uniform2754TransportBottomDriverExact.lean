import Uniform2754TransportBottomDriverMeter
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins meter meter_bind meter_hash metered execute)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
variable {sz : Sizes} (pg : Programs sz) (h : Hash) (tp : Coins) (sk : SecretKey)
    (adv : Adversary sz) (pk : PublicKey)

def resolve (z : Option (Forgery sz) × SigningLog sz) : OracleComp World Bool := do
  let some v := z.1 | return false
  let forged ← liftM (checkForgery pg pk z.2 v)
  return decide z.2.WithinLifetime && forged

def after : OracleComp World Bool := do
  let some key ← liftM (pg .keygen sk) | return false
  let z ← _root_.Alias29.Contest.interact pg sk adv key
  resolve pg key z

theorem finish_eq (z : Option (Forgery sz) × SigningLog sz) (u i : ℕ) :
    let r := Raw.eval h pg sk (finish pg pk z.1 z.2)
    meter h tp (resolve pg pk z) u i = (r.1,u+r.2.1,i) := by
  rcases z with ⟨_|v,log⟩
  · rfl
  have e := hash_eval h pg sk (fun ok => Raw.done (decide log.WithinLifetime && ok))
    (checkForgery pg pk log v)
  simp only [Raw.eval,Nat.add_zero] at e
  simp only [resolve,finish,meter_bind,meter_hash,e.1,e.2.1]
  rfl

theorem compile_eq (kg : evalWithAnswerFn h (pg .keygen sk) = some pk) :
    let r := Raw.eval h pg sk (compile pg adv tp pk)
    execute h tp (count (after pg sk adv) 0) 0 = (r.1,calls h (pg .keygen sk) + r.2.1) := by
  let u := calls h (pg .keygen sk)
  let z := replay pg h tp sk (adv pk) u 0
  have eq : meter h tp (_root_.Alias29.Contest.interact pg sk adv pk) u 0 = z :=
    replay_eq pg h tp sk (adv pk) u 0
  have e := player_eval pg h tp sk (finish pg pk) (adv pk) u 0 []
  simp only [List.nil_append] at e
  rw [metered]
  simp only [after,meter_bind,meter_hash,kg,Nat.zero_add]
  rw [eq,finish_eq]
  exact Prod.ext e.1.symm e.2.symm

theorem count_steps (low : ∀ m, 1 ≤ calls h (pg .sign (sk,m))) {A : Type} (t : Raw sz A) :
    (Raw.eval h pg sk t).2.2.length ≤ (Raw.eval h pg sk t).2.1 := by
  induction t with
  | done => simp [Raw.eval]
  | ask q next ih =>
    simp only [Raw.eval,List.length_cons]
    have := ih (h q)
    omega
  | sign m next ih =>
    simp only [Raw.eval,List.length_cons]
    have := ih (evalWithAnswerFn h (pg .sign (sk,m)))
    have := low m
    omega

theorem paid (kg : evalWithAnswerFn h (pg .keygen sk) = some pk)
    (floor : 3 ≤ calls h (pg .keygen sk))
    (low : ∀ m, 1 ≤ calls h (pg .sign (sk,m))) (Q : ℕ)
    (win : let r := execute h tp (count (after pg sk adv) 0) 0
           r.1 = true ∧ r.2 ≤ Q) :
    let r := Raw.eval h pg sk (compile pg adv tp pk)
    r.1 = true ∧ r.2.2.length ≤ Q-3 := by
  rw [compile_eq pg h tp sk adv pk kg] at win
  have len := count_steps pg h sk low (compile pg adv tp pk)
  exact ⟨win.1,by have := win.2; omega⟩

#print axioms compile_eq
#print axioms paid
end
end Uniform2754.Compiler
