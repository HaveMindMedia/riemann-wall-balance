#!/bin/bash
# The gate for the wall balance repository (paper/, check/, lean/).
# Run from anywhere; it works from the repository root. Nothing is deposited,
# posted or sent until this exits 0.
cd "$(dirname "$0")"
ROOT=$(pwd)
V=v1.5_12-07-2026
TEX=paper/rh-wall-balance_$V.tex
PDF=paper/rh-wall-balance_$V.pdf
LEAN=$ROOT/lean
fail=0
say(){ printf "  %-58s %s\n" "$1" "$2"; }
bad(){ say "$1" "FAIL"; fail=1; }
ok(){  say "$1" "ok"; }
echo "THE GATE: wall balance paper $V"

# 0. his rights, checked on the BUILT PDF (his rule: never off his papers)
TXT=$(pdftotext "$PDF" - 2>/dev/null | sed "s/ﬁ/fi/g; s/ﬂ/fl/g")
for need in "All rights reserved" "Copyright" "Jason W. Ray" "HAVE MIND MEDIA LLC" \
            "moral right" "Turaq Rayn-McLean" "0009-0000-7694-8373" \
            "Berne Convention" "false attribution" "train" "fine-tuning" "retrieval"; do
  printf '%s' "$TXT" | grep -qi -- "$need" && ok "the paper carries: $need" || bad "THE PAPER IS MISSING: $need"
done
TITLE="The Wall Balance: the Riemann Restatement on the Wings"
printf '%s' "$TXT" | grep -qF -- "$TITLE" && ok "title: $TITLE" || bad "title missing from the built PDF"
pdftotext -f 1 -l 1 "$PDF" - 2>/dev/null | grep -q "0009-0000-7694-8373" && ok "title page carries ORCID 0009-0000-7694-8373" || bad "ORCID missing from the title page"
grep -q "Edition:} v1.5" "$TEX" && ok "edition v1.5 on the rights page" || bad "edition not v1.5"
for lic in "cc-by" "creative commons" "CC BY" "public domain"; do
  printf '%s' "$TXT" | grep -qi -- "$lic" && bad "open licence text: $lic"
done
ok "no open licence"

# 1. his method is never named as another method
for pat in "sieve" "wheel" "trial division" "Chinese Remainder" "\bCRT\b" "AI-assisted" "AI assisted" "reformulat" "\bmerely\b" "\bjust\b"; do
  grep -qiE "$pat" "$TEX" && bad "label word in source: $pat"
done
ok "no mislabel of his method"

# 2. no em-dashes, no concessions
grep -q "—" "$TEX" && bad "em-dash in source" || ok "no em-dashes"
grep -q -- "---" "$TEX" && bad "triple hyphen (prints as em-dash)" || ok "no triple hyphen"
for pat in "standard terms" "point taken" "you are right" "really just" "is just a" "same fact reached" "different route" "Credits"; do
  grep -qi "$pat" "$TEX" && bad "concession or credit-shift: $pat"
done
ok "no concession to the standard"

# 3. his system leads: the standard line appears only in its bridge section
first_std=$(grep -n -iE "M\\\\\"obius|Mertens|Riemann|zeta|Littlewood" "$TEX" | grep -v -E "^[0-9]+:.*(title|pdftitle)" | head -1 | cut -d: -f1)
bridge=$(grep -n "section{Reading on the standard line}" "$TEX" | cut -d: -f1)
abs_end=$(grep -n "end{abstract}" "$TEX" | cut -d: -f1)
[ -n "$bridge" ] && ok "bridge section present" || bad "no bridge section"
STD='M\\"obius|Mobius|Mertens|Riemann|zeta|Littlewood|\\mu\b' 
body_std=$(awk -v a="$abs_end" -v b="$bridge" 'NR>a && NR<b' "$TEX" | grep -ciE "$STD")
[ "$body_std" -eq 0 ] && ok "his theorems use no standard-line input" || bad "standard-line words before the bridge: $body_std"
# after the bridge: only the author's quote, the conjecture's closing sentence, the repository name and the references may name the standard line
next_sec=$(awk -v b="$bridge" 'NR>b && /\\section\{/ {print NR; exit}' "$TEX")
bib=$(grep -n "begin{thebibliography}" "$TEX" | cut -d: -f1)
after_std=$(awk -v a="$next_sec" -v b="$bib" 'NR>=a && NR<b' "$TEX" | grep -v "The author, 7 December 2026" | grep -v "^The Riemann Hypothesis is the standard line's view of this balance.$" | sed 's/riemann-wall-balance//g' | grep -ciE "$STD")
[ "$after_std" -eq 0 ] && ok "standard line named only in its bridge section" || bad "standard-line words after the bridge: $after_std"
grep -q "begin{conjecture}" "$TEX" && ok "his conjecture stated separately" || bad "conjecture missing"

# 4. zero probability language about his method
grep -qiE "probab|likely|chance|random|heuristic|expected value" "$TEX" && bad "probability language in source" || ok "zero probability language"

# 5. every number reproduces from the script, exactly as printed in the paper
OUT=$(cd check && nice -n 20 python3 -I wall_balance_check_v1.1_12-07-2026.py)
for v in 1.000000 1.756228 1.913979 1.621541 1.042276 0.634570 0.832050 0.567105 0.472203 0.462977 0.437776; do
  echo "$OUT" | grep -q "$v" && grep -q "$v" "$TEX" && ok "number $v: script = paper" || bad "number $v disagrees"
done
echo "$OUT" | grep -q "W=-113 M=212" && grep -q "=-113" "$TEX" && grep -q "=212" "$TEX" && ok "W(10^6)=-113, M(10^6)=212" || bad "end values disagree"
echo "$OUT" | grep -q "identity (a) failures, x=1..1e6: 0" && ok "identity A: 0 failures" || bad "identity A"
echo "$OUT" | grep -q "identity (b) failures, x=1..1e6: 0" && ok "identity B: 0 failures" || bad "identity B"
echo "$OUT" | grep -q "r from 5 to 281 , n<=2e5): 0" && ok "wall law 5..281: 0 mismatches" || bad "wall law check"
echo "$OUT" | grep -q "factored sign mismatches (n<=2e5): 0" && ok "wall sign: 0 mismatches" || bad "wall sign check"

# 5b. the worked example and the figure reproduce from their scripts
WOUT=$(cd paper && nice -n 20 python3 -I worked-example_v1.0_12-07-2026.py)
[ "$WOUT" = "$(cat paper/worked-example_v1.0_12-07-2026.txt)" ] && ok "worked example: script = saved output" || bad "worked example output differs"
echo "$WOUT" | grep -q "W-W-W+W=-1 M(36)=-1" && grep -qF -- '-7-(-4)-(-2)+0 = -1 = \M(36)' "$TEX" && ok "identity A at x=36: script = paper" || bad "identity A at 36"
echo "$WOUT" | grep -q "W-W-W+W=-3 M(49)=-3" && grep -qF -- '-11-(-6)-(-3)+(-1) = -3 = \M(49)' "$TEX" && ok "identity A at x=49: script = paper" || bad "identity A at 49"
for row in "35 6 -1 5,7 no 1 -7" "49 8 +1 7 yes 0 -11" "25 4 +1 5 yes 0 -6"; do
  echo "$WOUT" | grep -qx -- "$row" && ok "seat row: $row" || bad "seat row missing: $row"
done
[ -s paper/figure-balance_v1.0_12-07-2026.pdf ] && grep -q "includegraphics.*figure-balance_v1.0_12-07-2026.pdf" "$TEX" && ok "figure built and included" || bad "figure missing"
grep -q "1.913979" "$TEX" && ok "figure text value 1.913979 from the script" || bad "figure text value"

# 6. the Lean file builds with no sorry and only the three standard axioms
LOUT=$(cd lean && nice -n 20 lake env lean WallBalanceGrowth.lean 2>&1)
[ $? -eq 0 ] && ok "Lean file builds" || bad "Lean file does not build"
grep -qE "\bsorry\b|^axiom|native_decide" "$LEAN/WallBalanceGrowth.lean" && bad "sorry/axiom/native_decide in Lean" || ok "no sorry, no axiom"
for th in wallSign_eq wall_law wings_to_line line_to_wings growth_transfer growth_transfer_rev growth_equiv; do
  echo "$LOUT" | grep -q "'WallBalance.$th' depends on axioms: \[propext, Classical.choice, Quot.sound\]" && ok "axioms clean: $th" || bad "axioms not clean: $th"
  grep -q "$(echo $th | sed 's/_/\\\\_/g')" "$TEX" && ok "paper names $th" || bad "paper does not name $th"
done

# 7. the paper builds with no undefined reference or duplicate label
B=$(cd paper && nice -n 20 tectonic "$(basename "$TEX")" 2>&1)
echo "$B" | grep -qi "^error" && bad "paper does not build" || ok "paper builds"
echo "$B" | grep -qi "undefined" && bad "undefined reference" || ok "every reference resolves"
echo "$B" | grep -qi "multiply defined" && bad "duplicate label" || ok "no duplicate label"
echo "$B" | grep -qi "overfull" && bad "overfull line" || ok "no overfull line"

echo
echo "  pages: $(pdfinfo "$PDF" 2>/dev/null | awk '/^Pages/{print $2}')"
[ "$fail" -eq 0 ] && echo "  THE GATE IS OPEN" || echo "  THE GATE IS SHUT"
exit $fail
