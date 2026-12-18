set -eu
for m in "$@";do
 echo "waiting for $m"
 for dep in $(awk '/^import /{print $2}' "$m.lean");do
   while ! test -s "$dep.olean";do sleep 30;done
 done
 echo "checking $m"
 LEAN_RSS_LIMIT_KIB=15728640 bash alias29_test.sh "$m"
done
