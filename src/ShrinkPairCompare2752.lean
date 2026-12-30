import Alias29PairRows
import Alias29PortPairTab
import Alias29SearchCost

set_option maxRecDepth 100000
namespace ShrincsGolfCandidate.Match.Pair
theorem sameLaw : [2,3,4].map ShrinkPairRows2752.law = [tab2,tab3,tab4] := rfl
#print axioms sameLaw
end ShrincsGolfCandidate.Match.Pair

namespace Alias29.SearchCost
theorem sameSearch : [2,3,4].map ShrinkPairRows2752.search = [tab2,tab3,tab4] := rfl
#print axioms sameSearch
end Alias29.SearchCost
