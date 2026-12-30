#!/bin/sh
set -eu
d=$(mktemp -d)
echo "Rebuilding into $d"
compile() {
    "${CXX:-g++}" -std=c++20 -O3 -march=native "$@"
}
compare() {
    awk '/^paths/ || /^accept/ {print;next} {print $1,$2,$3}' "$1" > "$d/actual"
    awk '/^paths/ || /^accept/ {print;next} {print $1,$2,$3}' "$2" > "$d/expected"
    diff -u "$d/expected" "$d/actual"
    echo "$2 matched"
}
for n in 4 5 6 7
do
    compile -DORDER="$n" fast.cpp -o "$d/fwd"
    "$d/fwd" > "$d/fast$n" 2>"$d/err$n"
    compare "$d/fast$n" "fast$n.log"
done
compile five.cpp -o "$d/five"
"$d/five" > "$d/five.log"
diff -u five.log "$d/five.log"
cat "$d/five.log"
compile -DORDER=7 back.cpp -o "$d/back7"
"$d/back7" 86 > "$d/check7.log" 2>"$d/check7.stats"
compare "$d/check7.log" check7.log
awk '/^paths/ {total+=$4;ok+=$5} END {print "Order 7 paths",total,"routable",ok; if(total!=20845132 || ok!=0)exit 1}' "$d/check7.log"
