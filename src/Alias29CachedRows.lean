import CacheSliceTab0
import CacheSliceTab24
import CacheSliceTab48
import CacheSliceTab72
import CacheSliceTab96
import CacheSliceTab120
import CacheSliceTab144
import CacheSliceTab168
import CacheSliceTab192
import CacheSliceTab216
import CacheSliceTab240
import CacheSliceTab264
import CacheSliceTab288
import CacheSliceTab312
import CacheSliceTab336
import CacheSliceTab360
import CacheSliceTab384
import CacheSliceTab408
import CacheSliceTab432
import CacheSliceTab456
import CacheSliceTab480
import CacheSliceTab504
import CacheSliceTab528
import CacheSliceTab552
import CacheSliceTab576
import CacheSliceTab600
import CacheSliceTab624
import CacheSliceTab648
import CacheSliceTab672
import CacheSliceTab696
import CacheSliceTab720
import CacheSliceTab744
import CacheSliceTab768
import CacheSliceTab792
import CacheSliceTab816
import CacheSliceTab840
import CacheSliceTab864
import CacheSliceTab888
import CacheSliceTab912
import CacheSliceTab936
import CacheSliceTab960
namespace Alias29.FastRows
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1300000
theorem fromMark (b s m k a c : Nat) {v : Int} (h : markValue b s m k a c base = v) :
    Cache.valid (.entry ⟨true,b,s,m,k,a,c⟩ v) := h
theorem fromGrid (b s m k a c : Nat) {v : Int} (h : code b s m k a c = v) :
    Cache.valid (.entry ⟨false,b,s,m,k,a,c⟩ v) := h
theorem branch (i : Nat) {l r : Cache} (hl : l.valid) (hr : r.valid) :
    Cache.valid (.fork i l r) := ⟨hl,hr⟩

def known : Cache := (.fork 105449 (.fork 17892 (.fork 12107 (.fork 10458 (.fork 10368 tab0
 tab24)
 (.fork 11047 tab48
 (.fork 11130 tab72
 tab96)))
 (.fork 14460 (.fork 12889 tab120
 tab144)
 (.fork 17209 tab168
 (.fork 17270 tab192
 tab216))))
 (.fork 69370 (.fork 18088 (.fork 17948 tab240
 tab264)
 (.fork 68701 tab288
 (.fork 68804 tab312
 tab336)))
 (.fork 105023 (.fork 69448 tab360
 tab384)
 (.fork 105108 tab408
 (.fork 105364 tab432
 tab456)))))
 (.fork 112309 (.fork 108536 (.fork 105764 (.fork 105703 tab480
 tab504)
 (.fork 106773 tab528
 (.fork 107409 tab552
 tab576)))
 (.fork 111883 (.fork 109127 tab600
 tab624)
 (.fork 111968 tab648
 (.fork 112224 tab672
 tab696))))
 (.fork 163394 (.fork 112624 (.fork 112563 tab720
 tab744)
 (.fork 112861 tab768
 (.fork 163328 tab792
 tab816)))
 (.fork 164010 (.fork 163669 tab840
 (.fork 163730 tab864
 tab888))
 (.fork 164067 tab912
 (.fork 164307 tab936
 tab960))))))
theorem validRows : known.valid := (branch 105449 (branch 17892 (branch 12107 (branch 10458 (branch 10368 tab0ok tab24ok) (branch 11047 tab48ok (branch 11130 tab72ok tab96ok))) (branch 14460 (branch 12889 tab120ok tab144ok) (branch 17209 tab168ok (branch 17270 tab192ok tab216ok)))) (branch 69370 (branch 18088 (branch 17948 tab240ok tab264ok) (branch 68701 tab288ok (branch 68804 tab312ok tab336ok))) (branch 105023 (branch 69448 tab360ok tab384ok) (branch 105108 tab408ok (branch 105364 tab432ok tab456ok))))) (branch 112309 (branch 108536 (branch 105764 (branch 105703 tab480ok tab504ok) (branch 106773 tab528ok (branch 107409 tab552ok tab576ok))) (branch 111883 (branch 109127 tab600ok tab624ok) (branch 111968 tab648ok (branch 112224 tab672ok tab696ok)))) (branch 163394 (branch 112624 (branch 112563 tab720ok tab744ok) (branch 112861 tab768ok (branch 163328 tab792ok tab816ok))) (branch 164010 (branch 163669 tab840ok (branch 163730 tab864ok tab888ok)) (branch 164067 tab912ok (branch 164307 tab936ok tab960ok))))))
theorem readRows (q : Query) : known.read q = q.compute := Cache.correct known validRows q
#print axioms readRows
#print axioms fromMark
#print axioms fromGrid
#print axioms branch
#print axioms validRows
end Alias29.FastRows
