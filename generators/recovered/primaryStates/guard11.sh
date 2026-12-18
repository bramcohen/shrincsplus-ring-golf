set -eu
for m in "$@";do
 echo "waiting for $m"
 for dep in $(awk '/^import /{print $2}' "$m.lean");do
   case "$dep" in Lean.*|Mathlib*) continue;; esac
   while ! test -s "$dep.olean";do sleep 30;done
 done
 echo "checking $m"
 LEAN_RSS_LIMIT_KIB=11534336 bash alias29_test.sh "$m"
done
