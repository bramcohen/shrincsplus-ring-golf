import Alias29PinAllBank
namespace Alias29.FastEnd.Book
def test : Book → Bool
  | line k j d z v => (evaluate k j 9 d 1+1 == (z:Int)) && (evaluate k j 9 d z == (v:Int))
  | fork _ l r => test l && test r
theorem passes (t : Book) (ok : t.test=true) : t.valid := by
  induction t with
  | line k j d z v => simpa [test,valid] using ok
  | fork c l r il ir =>
    rw [test,Bool.and_eq_true] at ok
    exact ⟨il ok.1,ir ok.2⟩
end Alias29.FastEnd.Book
