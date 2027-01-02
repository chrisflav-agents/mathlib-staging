#!/bin/bash
# runs stabgens.py on the rows [$1, $2) in chunks of at most 7 minutes until all rows are done
cd "$(dirname "$0")"
for k in $(seq 1 200); do
  out=$(timeout 470 nice -n 19 python3 -I stabgens.py $1 $2 $3 420 2>&1 | tail -1)
  echo "$out"
  n=$(echo "$out" | sed -n 's/.*rows done \([0-9]*\).*/\1/p')
  [ "$n" = "$(( $2 - $1 ))" ] && break
done
