#!/bin/bash
# runs stabfix.py on the rows [$1, $2) in chunks of at most 7 minutes until all rows are done
cd "$(dirname "$0")"
for k in $(seq 1 200); do
  out=$(timeout 470 nice -n 19 python3 -I stabfix.py $1 $2 420 2>&1 | tail -1)
  echo "$out"
  n=$(echo "$out" | sed -n 's/.*rows done \([0-9]*\).*/\1/p')
  [ "$n" = "$(( $2 - $1 ))" ] && break
  echo "$out" | grep -q "Error" && break
done
