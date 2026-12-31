#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=".:${LEAN_PATH:-}"
lean --version
for x in AMIG_quadratic Sidon Prime Groups Bound Least Join Arms Bridge Exact Uniform AllOrders Three Circuit Balanced Hand Force EqualThree CompleteThree Arithmetic General Period SharpLower Paired OddLabels Attain Coprime Blocks Panels BlockResult; do
 echo "$x"
 lean -DwarningAsError=true -o "$x.olean" "$x.lean"
done
echo exit=0
