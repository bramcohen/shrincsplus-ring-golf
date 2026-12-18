set -eu
m=$1
shift
for dep in "$@";do
  while ! test -s "Uniform2753$dep.olean";do
    if grep -Eq 'error:|error\(|sorryAx|guard.hit' "Uniform2753$dep.lean.log" 2>/dev/null;then echo "failed $dep";exit 1;fi
    sleep 10
  done
done
LEAN_RSS_LIMIT_KIB=15728640 bash alias29_test.sh Uniform2753$m
